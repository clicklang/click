//! Prepared typed match and constructor payloads. Arm bindings scope only the
//! corresponding body; the scrutinee is outside every arm. No constructor
//! selection or schema checking happens at this representation boundary.
use super::*;

#[cfg(test)]
thread_local! {
    static SCALAR_MATCH_OUTPUTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelMatchArm {
    pub(crate) variant: String,
    pub(crate) bindings: Vec<KernelTerm>,
    pub(crate) binding_names: BindingNames,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelMatch {
    pub(crate) result_type: KernelType,
    /// Scrutinee followed by arm bodies, in arm order. Declarations live
    /// in their arm scopes and are not ordinary expression children.
    pub(crate) arguments: Vec<KernelTerm>,
    pub(crate) arms: Vec<KernelMatchArm>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelConstructor {
    pub(crate) algebraic_type: AlgebraicType,
    pub(crate) variant: String,
    pub(crate) fields: Vec<KernelTerm>,
}

fn import_value(import: &mut KernelTermImport, value: &AlgebraicValue) -> KernelTerm {
    match value {
        AlgebraicValue::Program(value) => import.program_value(value),
        AlgebraicValue::Integer(value) => import.integer(&value.clone().into()),
        AlgebraicValue::Algebraic(value) => {
            import.argument(&PureFunctionArgument::algebraic(value.clone()))
        }
    }
}

fn export_value(
    export: &mut KernelTermExport,
    value: &KernelTerm,
) -> Result<AlgebraicValue, &'static str> {
    match export.argument(value)? {
        PureFunctionArgument::Value(value) => Ok(AlgebraicValue::Program(value)),
        PureFunctionArgument::Integer(value) => Ok(AlgebraicValue::Integer(value.as_ref().clone())),
        PureFunctionArgument::Algebraic(value) => {
            Ok(AlgebraicValue::Algebraic(value.into_old_form()))
        }
        _ => Err("unsupported match field carrier"),
    }
}

impl KernelTerm {
    /// Reading the truth of a C bool match observes its written arms at UInt8.
    /// The scrutinee and declarations stay outside this change of carrier.
    pub(in crate::kernel) fn boolean_match_truth(&self) -> Option<Self> {
        if self.ty() != &KernelType::Program(ProgramType::Bool)
            || !matches!(self.node(), KernelTermNode::Match(_))
        {
            return None;
        }
        let byte = MachineIntegerType::UInt8;
        let word = self
            .map_children_cached(
                |_| None,
                |term| match term.node() {
                    KernelTermNode::Match(matched) => Some(&matched.arguments[1..]),
                    _ => None,
                },
                |body| {
                    if let Some(PureFunctionArgument::Value(ProgramValue::Bool(word))) =
                        body.written_argument()
                    {
                        return Ok(Self::retained_machine_operand(byte, word.operand_view()));
                    }
                    let Some(ProgramValue::Bool(word)) = body.boolean_value() else {
                        return Err("expected Boolean arm");
                    };
                    Ok(Self::retained_machine_operand(byte, word.operand_view()))
                },
                |term, bodies| {
                    let KernelTermNode::Match(matched) = term.node() else {
                        unreachable!()
                    };
                    Ok(KernelMatch::new(
                        KernelType::Program(byte.program_type()),
                        matched.arguments[0].clone(),
                        matched.arms.iter().cloned().zip(bodies).collect(),
                    )?
                    .into_term())
                },
            )
            .ok()?;
        Some(Self::nonzero_byte(word))
    }
}

impl KernelMatchArm {
    pub(crate) fn import(
        import: &mut KernelTermImport,
        variant: &str,
        bindings: &[AlgebraicValue],
        body: KernelTerm,
        binding_names: &BindingNames,
    ) -> (Self, KernelTerm) {
        (
            Self::import_declaration(import, variant.into(), bindings, binding_names.clone()),
            body,
        )
    }

    fn import_declaration(
        import: &mut KernelTermImport,
        variant: String,
        bindings: &[AlgebraicValue],
        binding_names: BindingNames,
    ) -> Self {
        Self {
            variant,
            bindings: bindings
                .iter()
                .map(|value| import_value(import, value))
                .collect(),
            binding_names,
        }
    }
    pub(in crate::kernel) fn export_binding(
        binding: &KernelTerm,
        export: &mut KernelTermExport,
    ) -> Result<AlgebraicValue, &'static str> {
        export_value(export, binding)
    }

    pub(crate) fn export_bindings(
        &self,
        export: &mut KernelTermExport,
    ) -> Result<Vec<AlgebraicValue>, &'static str> {
        self.bindings
            .iter()
            .map(|value| Self::export_binding(value, export))
            .collect()
    }
}

impl KernelMatch {
    /// Retained Integer comparisons accept shallow, total arithmetic over
    /// scalar payloads. Inspect prepared roots without exporting arm bodies.
    pub(crate) fn retains_known_integer_comparison(&self) -> bool {
        if self.result_type != KernelType::Integer {
            return false;
        }
        let KernelTermNode::Constructor(constructor) = self.arguments[0].node() else {
            return false;
        };
        crate::instrumentation::record_deterministic_work(constructor.fields.len());
        constructor.fields.iter().all(|field| match field.node() {
            KernelTermNode::IntegerLiteral(_) => true,
            KernelTermNode::Variable(variable) => {
                matches!(
                    field.ty(),
                    KernelType::Integer | KernelType::Program(ProgramType::Int32)
                ) && !crate::kernel::is_load_variable(variable)
            }
            _ => {
                field.ty() == &KernelType::Program(ProgramType::Int32)
                    && MachineOperandView::Shared(field).direct_literal().is_some()
            }
        }) && self
            .arms
            .iter()
            .zip(&self.arguments[1..])
            .all(|(arm, body)| {
                crate::instrumentation::record_deterministic_work(arm.bindings.len() + 1);
                let atom = |value: &KernelTerm| match value.node() {
                    KernelTermNode::IntegerLiteral(_) => true,
                    KernelTermNode::MachineObservation {
                        format: MachineIntegerType::Int32,
                        operand,
                    } => arm.bindings.contains(operand),
                    KernelTermNode::Variable(_) => arm.bindings.contains(value),
                    _ => false,
                };
                match body.node() {
                    KernelTermNode::IntegerOperation {
                        operator: KernelIntegerOperator::Add | KernelIntegerOperator::Subtract,
                        arguments,
                    } => arguments.iter().all(atom),
                    _ => atom(body),
                }
            })
    }

    pub(crate) fn has_simple_int32_arms(&self) -> bool {
        self.result_type == KernelType::Program(ProgramType::Int32)
            && self
                .arms
                .iter()
                .zip(&self.arguments[1..])
                .all(|(arm, body)| {
                    MachineOperandView::Shared(body).direct_literal().is_some()
                        || arm.bindings.iter().any(|binding| binding == body)
                })
    }

    pub(crate) fn into_term(self) -> KernelTerm {
        KernelTerm::intern(self.result_type.clone(), KernelTermNode::Match(self))
    }

    pub(crate) fn new(
        result_type: KernelType,
        scrutinee: KernelTerm,
        arms: Vec<(KernelMatchArm, KernelTerm)>,
    ) -> Result<Self, &'static str> {
        crate::instrumentation::record_deterministic_work(arms.len() + 1);
        if !matches!(scrutinee.ty(), KernelType::Algebraic(_)) {
            return Err("match scrutinee is not algebraic");
        }
        // A C bool arm can carry either a raw program word or a logical Bool.
        if arms.iter().any(|(_, body)| {
            body.ty() != &result_type
                && !(result_type == KernelType::Program(ProgramType::Bool)
                    && body.ty() == &KernelType::Bool)
        }) {
            return Err("match arm result type differs");
        }
        let mut arguments = Vec::with_capacity(arms.len() + 1);
        arguments.push(scrutinee);
        let arms = arms
            .into_iter()
            .map(|(arm, body)| {
                arguments.push(body);
                arm
            })
            .collect();
        Ok(Self {
            result_type,
            arguments,
            arms,
        })
    }
    pub(crate) fn import_integer(
        import: &mut KernelTermImport,
        value: &IntegerTerm,
    ) -> Option<Self> {
        let IntegerTerm::AlgebraicMatch { scrutinee, arms } = value else {
            return None;
        };
        let scrutinee = import.algebraic(scrutinee);
        let arms = arms
            .iter()
            .map(|arm| {
                let body = import.integer(&arm.body);
                KernelMatchArm::import(
                    import,
                    &arm.variant,
                    &arm.bindings,
                    body,
                    &arm.binding_names,
                )
            })
            .collect();
        Some(Self::new(KernelType::Integer, scrutinee, arms).expect("native Integer match types"))
    }
    pub(in crate::kernel) fn from_written_machine_arms(
        format: MachineIntegerType,
        scrutinee: &AlgebraicTerm,
        arms: Vec<AlgebraicBitvectorMatchArm>,
    ) -> Self {
        enum Task {
            Body(OldMachineTerm),
            Finish(KernelTerm, Vec<KernelMatchArm>),
        }
        fn schedule(
            import: &mut KernelTermImport,
            scrutinee: &AlgebraicTerm,
            arms: Vec<AlgebraicBitvectorMatchArm>,
            pending: &mut Vec<Task>,
        ) {
            let scrutinee = import.algebraic(scrutinee);
            let (declarations, bodies): (Vec<_>, Vec<_>) = arms
                .into_iter()
                .map(|arm| {
                    let declaration = KernelMatchArm::import_declaration(
                        import,
                        arm.variant,
                        &arm.bindings,
                        arm.binding_names,
                    );
                    (declaration, Task::Body(arm.body))
                })
                .unzip();
            pending.push(Task::Finish(scrutinee, declarations));
            pending.extend(bodies.into_iter().rev());
        }

        // This path owns the written arms. Move each nested body into its
        // own task so deep matches retain exact inputs without cloning a prefix.
        let mut import = KernelTermImport::for_exact_field_inputs();
        let mut pending = Vec::new();
        let mut bodies = Vec::new();
        let ty = KernelType::Program(format.program_type());
        schedule(&mut import, scrutinee, arms, &mut pending);
        while let Some(task) = pending.pop() {
            match task {
                Task::Body(OldMachineTerm::AlgebraicMatch { scrutinee, arms }) => {
                    schedule(&mut import, &scrutinee, arms, &mut pending);
                }
                Task::Body(word) => bodies.push(import.machine(format, &word)),
                Task::Finish(scrutinee, declarations) => {
                    let children = bodies.split_off(bodies.len() - declarations.len());
                    let matched = Self::new(
                        ty.clone(),
                        scrutinee,
                        declarations.into_iter().zip(children).collect(),
                    )
                    .expect("written machine match types");
                    if pending.is_empty() {
                        return matched;
                    }
                    bodies.push(matched.into_term());
                }
            }
        }
        unreachable!("machine match root")
    }

    pub(crate) fn import_machine(
        import: &mut KernelTermImport,
        format: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Option<Self> {
        if !matches!(value, OldMachineTerm::AlgebraicMatch { .. }) {
            return None;
        }
        // Nested arms have the same result carrier. Import each match once,
        // while non-match bodies retain their written leaf or expression.
        let mut pending = vec![(value, false)];
        let mut bodies = Vec::new();
        while let Some((word, finish)) = pending.pop() {
            let OldMachineTerm::AlgebraicMatch { scrutinee, arms } = word else {
                bodies.push(KernelTerm::retained_machine_operand(format, word.into()));
                continue;
            };
            if !finish {
                pending.push((word, true));
                pending.extend(arms.iter().rev().map(|arm| (&arm.body, false)));
                continue;
            }
            let children = bodies.split_off(bodies.len() - arms.len());
            let matched = Self::from_scalar_arm_bodies(
                import,
                format.program_type(),
                scrutinee,
                arms,
                children.into_iter(),
            );
            if pending.is_empty() {
                return Some(matched);
            }
            bodies.push(matched.into_term());
        }
        unreachable!("machine match root")
    }

    pub(super) fn from_scalar_arm_bodies(
        import: &mut KernelTermImport,
        ty: ProgramType,
        scrutinee: &AlgebraicTerm,
        arms: &[AlgebraicBitvectorMatchArm],
        bodies: impl ExactSizeIterator<Item = KernelTerm>,
    ) -> Self {
        debug_assert_eq!(arms.len(), bodies.len());
        let scrutinee = import.algebraic(scrutinee);
        let arms = arms
            .iter()
            .zip(bodies)
            .map(|(arm, body)| {
                KernelMatchArm::import(
                    import,
                    &arm.variant,
                    &arm.bindings,
                    body,
                    &arm.binding_names,
                )
            })
            .collect();
        Self::new(KernelType::Program(ty), scrutinee, arms).expect("written scalar match types")
    }
    pub(crate) fn import_algebraic(
        import: &mut KernelTermImport,
        value: &AlgebraicTerm,
    ) -> Option<Self> {
        let AlgebraicTermNode::Match { scrutinee, arms } = &value.node else {
            return None;
        };
        let scrutinee = import.algebraic(scrutinee);
        let arms = arms
            .iter()
            .map(|arm| {
                let body = import.argument(&PureFunctionArgument::algebraic(arm.body.clone()));
                KernelMatchArm::import(
                    import,
                    &arm.variant,
                    &arm.bindings,
                    body,
                    &arm.binding_names,
                )
            })
            .collect();
        Some(
            Self::new(
                KernelType::Algebraic(value.algebraic_type.clone()),
                scrutinee,
                arms,
            )
            .expect("native algebraic match types"),
        )
    }
    pub(crate) fn export_scrutinee(
        &self,
        export: &mut KernelTermExport,
    ) -> Result<Box<AlgebraicTerm>, &'static str> {
        match export.argument(&self.arguments[0])? {
            PureFunctionArgument::Algebraic(value) => Ok(Box::new(value.into_old_form())),
            _ => Err("expected algebraic scrutinee"),
        }
    }
    pub(crate) fn export_integer(
        &self,
        export: &mut KernelTermExport,
    ) -> Result<IntegerTerm, &'static str> {
        if self.result_type != KernelType::Integer {
            return Err("expected Integer match");
        }
        Ok(IntegerTerm::AlgebraicMatch {
            scrutinee: self.export_scrutinee(export)?,
            arms: self
                .arms
                .iter()
                .zip(&self.arguments[1..])
                .map(|(arm, body)| {
                    Ok(AlgebraicIntegerMatchArm {
                        variant: arm.variant.clone(),
                        bindings: arm.export_bindings(export)?,
                        body: export.integer(body)?,
                        binding_names: arm.binding_names.clone(),
                    })
                })
                .collect::<Result<_, &'static str>>()?,
        })
    }
    pub(crate) fn export_machine(
        &self,
        export: &mut KernelTermExport,
    ) -> Result<OldMachineTerm, &'static str> {
        let KernelType::Program(ty) = self.result_type else {
            return Err("expected machine match");
        };
        let export_body = match ty {
            ProgramType::Bool | ProgramType::Float32 | ProgramType::Float64 => {
                |body: &KernelTerm| match KernelTermExport::default().argument(body)? {
                    PureFunctionArgument::Value(ProgramValue::Bool(word)) => {
                        KernelTermExport::condition_machine_operand(word.operand_root())
                    }
                    PureFunctionArgument::Value(ProgramValue::Float32(word)) => {
                        KernelTermExport::float_machine(word.root())
                    }
                    PureFunctionArgument::Value(ProgramValue::Float64(word)) => {
                        KernelTermExport::float_machine(word.root())
                    }
                    _ => Err("expected scalar match arm"),
                }
            }
            ty if MachineIntegerType::from_program_type(ty).is_some() => KernelTermExport::machine,
            _ => return Err("expected machine match"),
        };
        // A nested match contributes one completed word to its enclosing arm.
        // Moving those words avoids cloning or recursing through boxed prefixes.
        enum Task<'a> {
            Match(&'a KernelMatch),
            Body(&'a KernelTerm),
            Finish(&'a KernelMatch),
        }
        let mut pending = vec![Task::Match(self)];
        let mut bodies = Vec::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::Match(matched) => {
                    pending.push(Task::Finish(matched));
                    pending.extend(matched.arguments[1..].iter().rev().map(Task::Body));
                }
                Task::Body(body) => match body.node() {
                    KernelTermNode::Match(nested) => pending.push(Task::Match(nested)),
                    _ => bodies.push(export_body(body)?),
                },
                Task::Finish(matched) => {
                    let words = bodies.split_off(bodies.len() - matched.arms.len());
                    bodies.push(matched.export_scalar_arms(export, words.into_iter())?);
                }
            }
        }
        bodies.pop().ok_or("missing match output")
    }

    #[cfg(test)]
    pub(in crate::kernel) fn scalar_output_count() -> usize {
        SCALAR_MATCH_OUTPUTS.with(std::cell::Cell::get)
    }

    pub(super) fn export_scalar_arms(
        &self,
        export: &mut KernelTermExport,
        bodies: impl ExactSizeIterator<Item = OldMachineTerm>,
    ) -> Result<OldMachineTerm, &'static str> {
        #[cfg(test)]
        SCALAR_MATCH_OUTPUTS.with(|count| count.set(count.get() + 1));
        debug_assert_eq!(self.arms.len(), bodies.len());
        Ok(OldMachineTerm::AlgebraicMatch {
            scrutinee: self.export_scrutinee(export)?,
            arms: self
                .arms
                .iter()
                .zip(bodies)
                .map(|(arm, body)| {
                    Ok(AlgebraicBitvectorMatchArm {
                        variant: arm.variant.clone(),
                        bindings: arm.export_bindings(export)?,
                        body,
                        binding_names: arm.binding_names.clone(),
                    })
                })
                .collect::<Result<_, &'static str>>()?,
        })
    }
}

impl KernelConstructor {
    /// Select a written field without materializing its siblings or prefix.
    pub(crate) fn field(&self, variant: &str, index: usize) -> Option<&KernelTerm> {
        crate::instrumentation::record_deterministic_work(1);
        (self.variant == variant)
            .then(|| self.fields.get(index))
            .flatten()
    }

    pub(in crate::kernel) fn checked_schema(&self) -> Option<&AlgebraicVariantType> {
        if !self.algebraic_type.has_consistent_root_schema() {
            return None;
        }
        let schema = self
            .algebraic_type
            .variants
            .iter()
            .find(|v| v.name == self.variant)?;
        (schema.fields.len() == self.fields.len()).then_some(schema)
    }

    /// Check a selected field whose replacement still has a native carrier.
    pub(crate) fn checked_native_field(
        &self,
        field: &KernelTerm,
        expected: &AlgebraicValueType,
        export: &mut KernelTermExport,
    ) -> Option<AlgebraicValue> {
        let value = export_value(export, field).ok()?;
        value
            .is_well_formed_for(expected, &self.algebraic_type.schemas)
            .then_some(value)
    }

    #[cfg(test)]
    fn checked_native_fields(&self, export: &mut KernelTermExport) -> Option<Vec<AlgebraicValue>> {
        let schema = self.checked_schema()?;
        self.fields
            .iter()
            .zip(&schema.fields)
            .map(|(field, expected)| self.checked_native_field(field, expected, export))
            .collect()
    }

    pub(crate) fn into_term(self) -> KernelTerm {
        KernelTerm::intern(
            KernelType::Algebraic(self.algebraic_type.clone()),
            KernelTermNode::Constructor(self),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn datatype() -> AlgebraicType {
        let key = AlgebraicValueType::Algebraic {
            name: "Box".into(),
            arguments: vec![],
        };
        let variants: Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Box".into(),
            fields: vec![AlgebraicValueType::Integer],
        }]
        .into();
        AlgebraicType {
            rigid: false,
            name: "Box".into(),
            arguments: vec![],
            variants: variants.clone(),
            schemas: Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from([(
                key, variants,
            )]))),
        }
    }
    pub(super) fn scrutinee() -> AlgebraicTerm {
        AlgebraicTerm {
            algebraic_type: datatype(),
            node: AlgebraicTermNode::Variable(Variable(1)),
        }
    }
    fn binding() -> Vec<AlgebraicValue> {
        vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(2)))]
    }
    fn names() -> BindingNames {
        BindingNames::written(&["field".into()])
    }
    #[test]
    fn common_constructor_checked_fields_match_native_refusals() {
        let mut valid =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        valid.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(crate::kernel::int32(
                crate::kernel::StoredMachineTerm::variable(
                    crate::kernel::MachineIntegerType::Int32,
                    Variable(999653),
                ),
            ))],
        };
        let mut cases = vec![valid.clone()];
        let mut wrong_variant = valid.clone();
        if let AlgebraicTermNode::Constructor { variant, .. } = &mut wrong_variant.node {
            *variant = "Other".into();
        }
        cases.push(wrong_variant);
        let mut wrong_count = valid.clone();
        if let AlgebraicTermNode::Constructor { fields, .. } = &mut wrong_count.node {
            fields.clear();
        }
        cases.push(wrong_count);
        let mut wrong_type = valid.clone();
        if let AlgebraicTermNode::Constructor { fields, .. } = &mut wrong_type.node {
            fields[0] = AlgebraicValue::Integer(IntegerTerm::var(Variable(999653)));
        }
        cases.push(wrong_type);
        let mut wrong_schema = valid;
        wrong_schema.algebraic_type.name = "Missing".into();
        cases.push(wrong_schema);
        for native in cases {
            let root = KernelTermImport::default().algebraic(&native);
            let KernelTermNode::Constructor(constructor) = root.node() else {
                unreachable!()
            };
            assert_eq!(
                constructor
                    .checked_native_fields(&mut KernelTermExport::default())
                    .as_deref(),
                native.checked_constructor_fields()
            );
        }
    }

    #[test]
    fn machine_match_exports_a_registered_load_name_as_its_written_binding() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = crate::kernel::eval::load_variable_for_cell(
            &ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new())),
            &Address::symbolic(Variable(999654)),
            LoadKind::Int32,
        );
        let bindings = vec![AlgebraicValue::Program(crate::kernel::int32(
            crate::kernel::StoredMachineTerm::variable(
                crate::kernel::MachineIntegerType::Int32,
                variable,
            ),
        ))];
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let matched = KernelMatch::from_written_machine_arms(
            MachineIntegerType::Int32,
            &scrutinee,
            vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: bindings.clone(),
                binding_names: names(),
                body: OldMachineTerm::var(variable),
            }],
        );
        assert_eq!(
            matched.arms[0]
                .export_bindings(&mut KernelTermExport::default())
                .unwrap(),
            bindings
        );
        assert_eq!(matched.arms[0].binding_names.get(0), Some("field"));
    }

    #[test]
    fn nested_written_machine_matches_keep_typed_arms_during_import() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let program_type = format.program_type();
            let ty = KernelType::Program(program_type);
            let variable = Variable(996_101);
            let scrutinee =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(program_type)]);
            let mut written = OldMachineTerm::var(variable);
            for _ in 0..16 {
                written = OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee.clone()),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![AlgebraicValue::Program(format.symbolic_value(variable))],
                        binding_names: names(),
                        body: written,
                    }],
                };
            }
            let machine_outputs = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let imported = KernelTermImport::for_exact_field_inputs().machine(format, &written);
            let stored = crate::kernel::RetainedProgramValue::from(match format {
                MachineIntegerType::Int128 => ProgramValue::Int128(
                    crate::kernel::RetainedInt128::from_match_root(imported.clone()).unwrap(),
                ),
                MachineIntegerType::UInt128 => ProgramValue::UInt128(
                    crate::kernel::RetainedUInt128::from_match_root(imported.clone()).unwrap(),
                ),
                _ => unreachable!(),
            });
            let roots = [&imported, stored.root().expect("retained program value")];
            for root in roots {
                let mut current = root;
                for _ in 0..16 {
                    let KernelTermNode::Match(matched) = current.node() else {
                        panic!("nested retained match");
                    };
                    assert_eq!(current.ty(), &ty);
                    let binding = &matched.arms[0].bindings[0];
                    assert_eq!(binding.ty(), &ty);
                    let AlgebraicValue::Program(value) =
                        KernelMatchArm::export_binding(binding, &mut KernelTermExport::default())
                            .unwrap()
                    else {
                        panic!("expected a program field declaration");
                    };
                    assert_eq!(value.program_type(), program_type);
                    let (_, MachineOperandView::Shared(retained)) = value
                        .written_integer_operand()
                        .expect("exact wide declaration")
                    else {
                        panic!("expected a retained wide declaration");
                    };
                    assert_eq!(retained, binding);
                    assert_eq!(matched.arms[0].binding_names.get(0), Some("field"));
                    current = &matched.arguments[1];
                }
                assert_eq!(
                    MachineOperandView::Shared(current).variable(),
                    Some(&variable)
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), machine_outputs);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
            for root in roots {
                assert_eq!(KernelTermExport::machine(root).unwrap(), written);
            }
        }
    }

    fn numeric_match(format: MachineIntegerType, body: KernelTerm) -> KernelMatch {
        let mut import = KernelTermImport::default();
        let scrutinee = import.algebraic(&scrutinee());
        let arm = KernelMatchArm::import(
            &mut import,
            "Box",
            &binding(),
            body.with_machine_observation_type(format),
            &names(),
        );
        KernelMatch::new(
            KernelType::Program(format.program_type()),
            scrutinee,
            vec![arm],
        )
        .unwrap()
    }

    #[test]
    fn operator_import_distinguishes_a_numeric_child_from_a_retained_arm_or_fold_body() {
        use crate::kernel::test_terms::{int32_literal, int32_var};
        use written_unary::WrittenOperatorImport;
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let name = crate::kernel::eval::load_variable_for_cell_with_origin(
            &point,
            &Address::symbolic(Variable(996_104)),
            LoadKind::Int32,
            4,
            &point,
        );
        let child =
            KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, int32_var(name));
        let matched = numeric_match(format, child.clone()).into_term();
        let folded = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(996_105),
            Variable(996_106),
            [
                int32_literal(0),
                int32_literal(3),
                int32_literal(1),
                child.clone(),
            ],
        )
        .unwrap()
        .into_term();
        let exports = KernelTermExport::machine_export_count();
        for retained in [matched, folded] {
            for first in [false, true] {
                let index = usize::from(first);
                let mut args = [child.clone(), retained.clone()];
                args.swap(0, index);
                let root = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, args);
                let numeric = KernelTermImport::default()
                    .import_written_operator(&root, format, WrittenOperatorImport::Arithmetic)
                    .unwrap();
                assert_eq!(numeric.children()[1 - index], retained);
                assert!(matches!(
                    numeric.children()[index].children()[0].node(),
                    KernelTermNode::MemoryLoad { .. }
                ));
                assert_eq!(
                    KernelTermImport::for_exact_field_inputs()
                        .import_written_operator(&root, format, WrittenOperatorImport::Machine)
                        .unwrap(),
                    root
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn numeric_match_roots_preserve_observation_identity_and_typed_arms() {
        use crate::kernel::test_terms as t;
        let _session = crate::kernel::VerificationSession::enter();
        let body = t::int32_add(t::int32_variable(991981), t::int32_literal(1));
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let matched = numeric_match(format, body.clone());
            let native = matched
                .export_machine(&mut KernelTermExport::default())
                .unwrap();
            let a = matched.into_term();
            let b = KernelTermImport::default().machine(format, &native);
            assert!(matches!(a.node(), KernelTermNode::Match(_)));
            let exports = KernelTermExport::machine_export_count();
            let observed = SharedMachineIntegerTerm::observe_shared(format, a.clone()).unwrap();
            assert_eq!(
                observed,
                SharedMachineIntegerTerm::observe_shared(format, b.clone()).unwrap()
            );
            assert_eq!(
                observed,
                SharedMachineIntegerTerm::intern(format, native.clone())
            );
            assert!(crate::kernel::shared_machine_syntax_equal(&a, &b));
            let other = if format == MachineIntegerType::Int32 {
                MachineIntegerType::UInt64
            } else {
                MachineIntegerType::Int32
            };
            let reread = a.with_machine_observation_type(other);
            assert_eq!(
                SharedMachineIntegerTerm::observe_shared(other, reread).unwrap(),
                SharedMachineIntegerTerm::intern(other, native.clone())
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelTermExport::machine(&b).unwrap(), native);
        }
    }

    #[test]
    fn numeric_match_arms_retain_boolean_casts_in_arithmetic_storage() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let cast = KernelTerm::bool_cast(
                format,
                KernelTerm::variable(KernelType::Bool, Variable(991982)),
            )
            .unwrap();
            let sum = crate::kernel::test_terms::int32_add(
                cast.with_machine_observation_type(MachineIntegerType::Int32),
                crate::kernel::test_terms::int32_literal(1),
            );
            for body in [cast, sum] {
                let matched = numeric_match(format, body);
                let root = matched.into_term();
                let exports = KernelTermExport::machine_export_count();
                let observed = SharedMachineIntegerTerm::observe_shared(format, root.clone())
                    .expect("opaque arm leaves fit arithmetic storage");
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let written = KernelTermExport::machine(&root).unwrap();
                let imported = KernelTermImport::default().machine(format, &written);
                assert!(crate::kernel::shared_machine_syntax_equal(&root, &imported));
                assert_eq!(observed, SharedMachineIntegerTerm::intern(format, written));
            }
        }
    }

    #[test]
    fn numeric_match_imports_share_opaque_body_observation_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let call = crate::kernel::test_terms::click_call(
            "opaque_body",
            vec![],
            crate::kernel::DeclaredResultType::int32(),
        );
        let native = numeric_match(format, call)
            .export_machine(&mut KernelTermExport::default())
            .unwrap();
        let root = KernelTermImport::default().machine(format, &native);
        let exports = KernelTermExport::machine_export_count();
        let observed = SharedMachineIntegerTerm::observe_shared(format, root).unwrap();
        // Exercise a cold arithmetic import before `intern` records an alias.
        let arithmetic = KernelTermImport::default()
            .machine_arithmetic(format, &native)
            .unwrap();
        let imported =
            SharedMachineIntegerTerm::arithmetic_observation(format, arithmetic).unwrap();
        assert_eq!(observed, imported);
        assert_eq!(observed, SharedMachineIntegerTerm::intern(format, native));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn match_payload_round_trips_each_result_family_and_binding_names() {
        let mut import = KernelTermImport::default();
        let mut export = KernelTermExport::default();
        let integer = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee()),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Box".into(),
                bindings: binding(),
                body: IntegerTerm::Variable(Variable(2)).into(),
                binding_names: names(),
            }],
        };
        let common = KernelMatch::import_integer(&mut import, &integer).unwrap();
        assert_eq!(common.arms[0].bindings[0].ty(), &KernelType::Integer);
        assert_eq!(common.arms[0].binding_names.get(0), Some("field"));
        assert_eq!(common.export_integer(&mut export).unwrap(), integer);
        assert!(common.export_machine(&mut export).is_err());
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let native = numeric_match(format, crate::kernel::test_terms::int32_literal(7))
                .export_machine(&mut export)
                .unwrap();
            let common = KernelMatch::import_machine(&mut import, format, &native).unwrap();
            assert_eq!(common.arms[0].binding_names.get(0), Some("field"));
            assert_eq!(
                common.arguments[1].ty(),
                &KernelType::Program(format.program_type())
            );
            assert_eq!(common.export_machine(&mut export).unwrap(), native);
        }
        let native = AlgebraicTerm {
            algebraic_type: datatype(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(scrutinee()),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Box".into(),
                    bindings: binding(),
                    body: scrutinee(),
                    binding_names: names(),
                }],
            },
        };
        let common = KernelMatch::import_algebraic(&mut import, &native).unwrap();
        assert_eq!(export.algebraic(&common.into_term()).unwrap(), native);
    }
    #[test]
    fn constructor_equalities_retain_each_match_arms_written_names() {
        let _session = crate::kernel::VerificationSession::enter();
        let comparisons = ["first", "second"].map(|name| {
            let matched = AlgebraicTerm {
                algebraic_type: datatype(),
                node: AlgebraicTermNode::Match {
                    scrutinee: Box::new(scrutinee()),
                    arms: vec![AlgebraicResultMatchArm {
                        variant: "Box".into(),
                        bindings: binding(),
                        body: scrutinee(),
                        binding_names: BindingNames::written(&[name.to_owned()]),
                    }],
                },
            };
            let other = KernelMatch::test_scrutinee(vec![matched.algebraic_type.value_type()]);
            let mut outer = other.clone();
            outer.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Algebraic(matched)],
            };
            StoredConditionTerm::algebraic_equal(&outer, &other)
        });
        assert_eq!(comparisons[0], comparisons[1]);
        let roots = comparisons
            .each_ref()
            .map(|condition| condition.root().expect("shared equality"));
        assert_ne!(roots[0], roots[1]);
        let nested = comparisons.each_ref().map(|comparison| {
            StoredConditionTerm::boolean_equal_raw(
                comparison.clone(),
                StoredConditionTerm::constant(false),
            )
        });
        assert_eq!(nested[0], nested[1]);
        for (stored, expected) in nested.iter().zip(roots) {
            let root = stored.root().expect("shared enclosing Boolean equality");
            let KernelTermNode::BoolEqual { arguments } = root.node() else {
                panic!("expected Boolean equality")
            };
            assert_eq!(&arguments[0], expected);
        }
        let observed =
            roots.map(crate::kernel::primitives::integer::observation_identity::normalize);
        assert_eq!(observed[0], observed[1]);
        for (root, name) in roots.into_iter().zip(["first", "second"]) {
            let [outer, _] = BooleanOperandView::Shared(root)
                .written_algebraic_equality()
                .unwrap();
            let AlgebraicTermNode::Constructor { fields, .. } = &outer.node else {
                panic!("expected constructor")
            };
            let [AlgebraicValue::Algebraic(field)] = fields.as_slice() else {
                panic!("expected algebraic field")
            };
            let AlgebraicTermNode::Match { arms, .. } = &field.node else {
                panic!("expected match")
            };
            assert_eq!(arms[0].binding_names.get(0), Some(name));
        }
    }

    #[test]
    fn match_payload_preserves_arm_order_and_rejects_mixed_result_sorts() {
        let scrutinee =
            KernelTermImport::default().argument(&PureFunctionArgument::algebraic(scrutinee()));
        let arm = |name: &str, ty| {
            (
                KernelMatchArm {
                    variant: name.into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::variable(ty, Variable(if name == "second" { 4 } else { 5 })),
            )
        };
        let arms = vec![
            arm("second", KernelType::Integer),
            arm("first", KernelType::Integer),
        ];
        let common = KernelMatch::new(KernelType::Integer, scrutinee.clone(), arms).unwrap();
        assert_eq!(
            common
                .arms
                .iter()
                .map(|arm| arm.variant.as_str())
                .collect::<Vec<_>>(),
            ["second", "first"]
        );
        assert_eq!(common.arguments.len(), common.arms.len() + 1);
        assert_eq!(
            common.arguments[1],
            KernelTerm::variable(KernelType::Integer, Variable(4))
        );
        assert_eq!(
            common.arguments[2],
            KernelTerm::variable(KernelType::Integer, Variable(5))
        );
        assert!(
            KernelMatch::new(
                KernelType::Integer,
                scrutinee,
                vec![arm("Box", KernelType::Program(ProgramType::Int32))]
            )
            .is_err()
        );
        assert!(
            KernelMatch::new(
                KernelType::Integer,
                KernelTerm::integer_literal(0.into()),
                vec![]
            )
            .is_err()
        );
    }
    #[test]
    fn constructor_payload_retains_common_numeric_fields() {
        let field = IntegerTerm::Add(
            IntegerTerm::Variable(Variable(3)).into(),
            IntegerTerm::Constant(1.into()).into(),
        );
        let native = AlgebraicTerm {
            algebraic_type: datatype(),
            node: AlgebraicTermNode::Constructor {
                variant: "Box".into(),
                fields: vec![AlgebraicValue::Integer(field)],
            },
        };
        let common = KernelTermImport::default().algebraic(&native);
        let KernelTermNode::Constructor(constructor) = common.node() else {
            panic!("common constructor");
        };
        assert!(matches!(
            constructor.fields[0].node(),
            KernelTermNode::IntegerOperation { .. }
        ));
        assert_eq!(
            KernelTermExport::default().algebraic(&common).unwrap(),
            native
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/matches.rs");
}

impl KernelTermImport {
    /// Temporary native field-descriptor boundary for scoped match consumers.
    pub(crate) fn match_field(&mut self, value: &AlgebraicValue) -> KernelTerm {
        import_value(self, value)
    }
}

#[cfg(test)]
impl KernelMatch {
    /// The single variant declared by `test_scrutinee`. Accept a variable
    /// or a constructor so tests can change only the selected scrutinee.
    pub(crate) fn test_arm(
        scrutinee: KernelTerm,
        bindings: Vec<KernelTerm>,
        binding_names: BindingNames,
        body: KernelTerm,
    ) -> Self {
        let arm = KernelMatchArm {
            variant: "Arm".into(),
            bindings,
            binding_names,
        };
        Self::new(body.ty().clone(), scrutinee, vec![(arm, body)]).unwrap()
    }

    /// A program Boolean match can contain either a logical condition or a raw byte.
    pub(crate) fn test_boolean(body: ProgramValue) -> (KernelTerm, ProgramValue) {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let scrutinee = import.algebraic(&Self::test_scrutinee(Vec::new()));
        let body = import.argument(&PureFunctionArgument::Value(body));
        let arm = KernelMatchArm {
            variant: "Arm".into(),
            bindings: Vec::new(),
            binding_names: Default::default(),
        };
        let root = Self::new(
            KernelType::Program(ProgramType::Bool),
            scrutinee,
            vec![(arm, body)],
        )
        .unwrap()
        .into_term();
        let value = ProgramValue::Bool(RetainedBool::from_match(&root).unwrap());
        (root, value)
    }

    pub(crate) fn test_scrutinee(fields: Vec<AlgebraicValueType>) -> AlgebraicTerm {
        let key = AlgebraicValueType::Algebraic {
            name: "MatchScope".into(),
            arguments: vec![],
        };
        let variants: Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Arm".into(),
            fields,
        }]
        .into();
        AlgebraicTerm {
            algebraic_type: AlgebraicType {
                rigid: false,
                name: "MatchScope".into(),
                arguments: vec![],
                variants: variants.clone(),
                schemas: Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from([(
                    key, variants,
                )]))),
            },
            node: AlgebraicTermNode::Variable(Variable(991900)),
        }
    }
}
