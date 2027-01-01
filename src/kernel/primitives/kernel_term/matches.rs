//! Prepared typed match and constructor payloads. Arm bindings scope only the
//! corresponding body. Select the field declarations before introducing
//! binders. Derive the match result from the bodies before any reduction.
use super::*;

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static SCALAR_MATCH_OUTPUTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelMatchArm {
    pub variant: String,
    pub bindings: Vec<KernelTerm>,
    pub binding_names: BindingNames,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelMatch(MatchParts);

/// A pointer uses the same scoped match as other results. Its address
/// carries this producer so converting to a native pointer, naming a
/// resource or computing an offset does not erase the arm declarations.
/// The match owns only the scrutinee and arm terms, never its own pointer.
#[derive(Clone)]
pub struct PointerMatch {
    term: KernelTerm,
    // Evaluating a match creates fresh handles for its pointer binders.
    // Observe their complete values once, retaining the exact term for
    // evidence, substitution and printing.
    identity: KernelTerm,
    count: Option<KernelTerm>,
    // Proof metadata comes from the exact arms, never their logical key.
    origin: Option<Arc<ObjectTypeEvidence>>,
}

impl std::fmt::Debug for PointerMatch {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("PointerMatch")
            .field(&self.identity)
            .finish()
    }
}

impl PartialEq for PointerMatch {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}

impl Eq for PointerMatch {}

impl Hash for PointerMatch {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.identity.hash(state);
    }
}

impl Ord for PointerMatch {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.identity
            .fingerprint()
            .cmp(&other.identity.fingerprint())
            .then_with(|| self.identity.id().cmp(&other.identity.id()))
    }
}

impl PartialOrd for PointerMatch {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl PointerMatch {
    pub(in crate::kernel::primitives) fn id(&self) -> u64 {
        self.identity.id()
    }

    pub fn term(&self) -> &KernelTerm {
        &self.term
    }

    pub fn matched(&self) -> &KernelMatch {
        let KernelTermNode::Match(matched) = self.term().node() else {
            unreachable!("pointer match")
        };
        matched
    }

    pub fn program_type(&self) -> ProgramType {
        let KernelType::Program(ty) = self.term.ty() else {
            unreachable!("pointer match")
        };
        *ty
    }

    pub fn count(&self) -> Option<&KernelTerm> {
        self.count.as_ref()
    }

    /// The address already names this match. Only the original value
    /// can be replaced as a whole. A cast, displacement, narrowed array
    /// or independently supplied length must keep its own view.
    pub(in crate::kernel) fn is_whole_result(&self, value: &SharedPointer) -> bool {
        use crate::kernel::KernelArrayObject as Array;
        let p = value.node();
        if p.program_type != self.program_type()
            || !matches!(p.address.offset().node(), KernelAddressOffset::Constant(0))
            || value.element_count_root() != self.count()
        {
            return false;
        }
        match (p.qualifiers.as_deref(), self.origin.as_deref()) {
            (None, None) => {}
            (Some(q), Some(origin))
                if q.member_cast.is_none()
                    && q.object_class.as_ref() == Some(&origin.class)
                    && q.object_type_evidence
                        .as_ref()
                        .is_some_and(|e| e.same_source(origin)) => {}
            _ => return false,
        }
        if p.program_type.is_function_pointer() {
            p.provenance.is_null() && matches!(p.array, Array::Allocation)
        } else {
            p.provenance == p.address
                && matches!(&p.array, Array::Opaque(Some(owner)) if owner == &p.address)
        }
    }

    fn new(term: KernelTerm) -> Self {
        let identity = crate::kernel::primitives::integer::observation_identity::normalize(&term);
        let mut source = Self {
            term,
            identity,
            count: None,
            origin: None,
        };
        if source.program_type().is_object_pointer() {
            let arms = source.matched().arguments[1..]
                .iter()
                .map(KernelTerm::pointer_payload);
            let (_, origin) = ObjectTypeEvidence::common_origin(None, arms);
            source.origin = origin.map(Arc::new);
        } else if source.program_type().is_slice_pointer() {
            // Project the count under the very same binders as the data.
            source.count = Some(
                source
                    .matched()
                    .map_bodies(KernelType::Program(ProgramType::UInt64), |arm| {
                        arm.pointer_payload()
                            .and_then(SharedPointer::element_count_root)
                            .expect("wide pointer arm")
                            .clone()
                    })
                    .expect("slice counts have type uint64")
                    .into_term(),
            );
        }
        source
    }

    pub(in crate::kernel) fn rewritten(&self, term: KernelTerm) -> Option<Self> {
        if self.term == term {
            return Some(self.clone());
        }
        (self.term.ty() == term.ty() && matches!(term.node(), KernelTermNode::Match(_)))
            .then(|| Self::new(term))
    }

    pub(in crate::kernel) fn pointer(&self) -> Pointer {
        let address = Address::new(AddressBase::Match(self.clone()), AddressOffset::constant(0));
        let ty = self.program_type();
        match self.count() {
            Some(count) => Pointer::new(address, ty.slice_data_type())
                .with_element_count(count.clone())
                .with_type(ty),
            None => {
                Pointer::new(address, ty).with_object_type_evidence(self.origin.as_deref().cloned())
            }
        }
    }
}

/// Visitors borrow the full layout. Only match formation and scoped
/// updates can install that layout on a term.
impl std::ops::Deref for KernelMatch {
    type Target = MatchParts;
    fn deref(&self) -> &MatchParts {
        &self.0
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct MatchParts {
    pub result_type: KernelType,
    /// Scrutinee followed by arm bodies, in arm order. Declarations live
    /// in their arm scopes and are not ordinary expression children.
    pub arguments: Vec<KernelTerm>,
    pub arms: Vec<KernelMatchArm>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelConstructor(ConstructorParts);

impl std::ops::Deref for KernelConstructor {
    type Target = ConstructorParts;
    fn deref(&self) -> &ConstructorParts {
        &self.0
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct ConstructorParts {
    pub algebraic_type: AlgebraicType,
    pub variant: String,
    pub fields: Vec<KernelTerm>,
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
    if let KernelType::Program(ty) = value.ty()
        && let Some(format) = MachineIntegerType::from_program_type(*ty)
    {
        return KernelTermExport::machine_program_value(format, value).map(AlgebraicValue::Program);
    }
    KernelTermExport::algebraic_field(export.argument(value)?, "unsupported match field carrier")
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
            .fold_selected(
                |term| matches!(term.ty(), KernelType::Algebraic(_)).then(|| term.clone()),
                |term| matches!(term.node(), KernelTermNode::Match(_)),
                |body| {
                    if let Some(crate::kernel::program_argument!(ProgramValue::Bool(word))) =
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
                    Ok(KernelMatch::from_selected_arms(
                        matched.arguments[0].clone(),
                        matched
                            .arms
                            .iter()
                            .cloned()
                            .zip(bodies.into_iter().skip(1))
                            .collect(),
                    )?
                    .into_term())
                },
            )
            .ok()?;
        Some(Self::nonzero_byte(word))
    }
}

impl KernelMatchArm {
    pub fn written_bindings(&self) -> Option<Vec<AlgebraicValue>> {
        self.export_bindings(&mut KernelTermExport::default()).ok()
    }

    pub(crate) fn import(
        import: &mut KernelTermImport,
        variant: &str,
        bindings: &[AlgebraicValue],
        body: KernelTerm,
        binding_names: &BindingNames,
    ) -> (Self, KernelTerm) {
        let declaration = Self {
            variant: variant.into(),
            bindings: bindings
                .iter()
                .map(|value| import_value(import, value))
                .collect(),
            binding_names: binding_names.clone(),
        };
        (declaration, body)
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
    /// The scrutinee is outside every arm. Each declaration scopes only
    /// the corresponding body, in the order established at formation.
    pub(in crate::kernel) fn scoped_arms(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&KernelMatchArm, &KernelTerm)> + ExactSizeIterator {
        self.arms.iter().zip(&self.arguments[1..])
    }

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

    pub fn into_term(self) -> KernelTerm {
        KernelTerm::intern(self.result_type.clone(), KernelTermNode::Match(self))
    }

    /// Give pointer results the complete value carrier required by
    /// comparisons, loads and resource arguments. Case selection is a
    /// checker operation and does not affect the term built here.
    pub(in crate::kernel) fn into_program_result(self) -> KernelTerm {
        let term = self.into_term();
        if matches!(term.ty(), KernelType::Program(ty) if ty.is_pointer()) {
            KernelTerm::shared_pointer_value(PointerMatch::new(term).pointer().into_shared())
        } else {
            term
        }
    }

    /// The source evaluator selects variants and constructs the binders in
    /// their declarations' field types. Derive the result from the resulting
    /// expression children. A match over C bools retains its storage role
    /// even when the first arm is a logical Boolean.
    pub(in crate::kernel) fn from_selected_arms(
        scrutinee: KernelTerm,
        arms: Vec<(KernelMatchArm, KernelTerm)>,
    ) -> Result<Self, &'static str> {
        let (_, first) = arms.first().ok_or("match must have at least one arm")?;
        let result = match first.ty() {
            KernelType::Bool => KernelType::Program(ProgramType::Bool),
            ty if !ty.is_term_result() => {
                return Err("match arms must be values");
            }
            ty => ty.clone(),
        };
        Self::assemble(result, scrutinee, arms)
    }

    fn assemble(
        result_type: KernelType,
        scrutinee: KernelTerm,
        arms: Vec<(KernelMatchArm, KernelTerm)>,
    ) -> Result<Self, &'static str> {
        crate::instrumentation::record_deterministic_work(arms.len() + 1);
        if !matches!(scrutinee.ty(), KernelType::Algebraic(_)) {
            return Err("match scrutinee is not algebraic");
        }
        let mut arguments = Vec::with_capacity(arms.len() + 1);
        let mut declarations = Vec::with_capacity(arms.len());
        arguments.push(scrutinee);
        for (arm, body) in arms {
            if !result_type.accepts_operand(body.ty()) {
                return Err("match arm result type differs");
            }
            arguments.push(body);
            declarations.push(arm);
        }
        Ok(Self(MatchParts {
            result_type,
            arguments,
            arms: declarations,
        }))
    }

    /// A selected equivalent witness can replace the scrutinee, with its
    /// own arm scopes left intact.
    pub(in crate::kernel) fn with_scrutinee(&self, value: KernelTerm) -> Option<Self> {
        if value.ty() != self.arguments[0].ty() {
            return None;
        }
        let mut result = self.clone();
        result.0.arguments[0] = value;
        Some(result)
    }

    /// Machine observations change the carrier of every body together.
    /// Bindings are declarations and do not participate in the observation.
    pub(in crate::kernel) fn observe_bodies(
        &self,
        format: MachineIntegerType,
        observe: impl FnMut(&KernelTerm) -> KernelTerm,
    ) -> Option<Self> {
        self.map_bodies(KernelType::machine_integer(format), observe)
    }

    pub(super) fn map_bodies(
        &self,
        ty: KernelType,
        mut observe: impl FnMut(&KernelTerm) -> KernelTerm,
    ) -> Option<Self> {
        crate::instrumentation::record_deterministic_work(self.arms.len());
        let mut arguments = Vec::with_capacity(self.arguments.len());
        arguments.push(self.arguments[0].clone());
        for body in &self.arguments[1..] {
            let value = observe(body);
            if value.ty() != &ty {
                return None;
            }
            arguments.push(value);
        }
        Some(Self(MatchParts {
            result_type: ty,
            arguments,
            arms: self.arms.clone(),
        }))
    }

    /// Scoped substitution can rename an arm's variables but cannot add
    /// or remove a binder, change its type, or select another constructor.
    pub(in crate::kernel) fn rewritten(
        &self,
        scrutinee: KernelTerm,
        arms: Vec<(KernelMatchArm, KernelTerm)>,
    ) -> Option<Self> {
        if self.arguments[0].ty() != scrutinee.ty() || arms.len() != self.arms.len() {
            return None;
        }
        for (original, (replacement, _)) in self.arms.iter().zip(&arms) {
            crate::instrumentation::record_deterministic_work(original.bindings.len() + 1);
            if original.variant != replacement.variant
                || original.bindings.len() != replacement.bindings.len()
                || original
                    .bindings
                    .iter()
                    .zip(&replacement.bindings)
                    .any(|(a, b)| a.ty() != b.ty())
            {
                return None;
            }
        }
        Self::assemble(self.result_type.clone(), scrutinee, arms).ok()
    }

    /// A machine observation's identity omits the written binder names.
    pub(in crate::kernel::primitives) fn observation_identity(
        &self,
        get: impl Fn(&KernelTerm) -> KernelTerm,
    ) -> Self {
        let arms = self
            .arms
            .iter()
            .zip(&self.arguments[1..])
            .map(|(arm, body)| {
                let declaration = KernelMatchArm {
                    variant: arm.variant.clone(),
                    bindings: arm.bindings.iter().map(&get).collect(),
                    binding_names: BindingNames::default(),
                };
                (declaration, get(body))
            })
            .collect();
        self.rewritten(get(&self.arguments[0]), arms)
            .expect("type-preserving match observation")
    }

    /// Native algebraic import already holds a flat sequence of children.
    pub(super) fn imported_algebraic(
        ty: AlgebraicType,
        arguments: Vec<KernelTerm>,
        arms: Vec<KernelMatchArm>,
    ) -> Self {
        Self(MatchParts {
            result_type: KernelType::Algebraic(ty),
            arguments,
            arms,
        })
    }

    /// Internal reader fixtures can exercise incomplete or malformed
    /// declarations that are unavailable through specification formation.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(
        result_type: KernelType,
        scrutinee: KernelTerm,
        arms: Vec<(KernelMatchArm, KernelTerm)>,
    ) -> Result<Self, &'static str> {
        Self::assemble(result_type, scrutinee, arms)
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
        Some(
            Self::assemble(KernelType::Integer, scrutinee, arms)
                .expect("native Integer match types"),
        )
    }

    pub fn import_algebraic(import: &mut KernelTermImport, value: &AlgebraicTerm) -> Option<Self> {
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
            Self::assemble(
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

    #[cfg(test)]
    pub(in crate::kernel) fn scalar_output_count() -> usize {
        SCALAR_MATCH_OUTPUTS.with(std::cell::Cell::get)
    }
}

/// A constructor in progress. Select the variant once, then consume
/// exactly its own field list in declaration order. The prefix moves
/// along a single evaluation path and splits only at a real branch.
pub(in crate::kernel) struct ConstructorBuilder<'d> {
    ty: &'d AlgebraicType,
    variant: &'d AlgebraicVariantType,
    fields: Vec<KernelTerm>,
}

impl Clone for ConstructorBuilder<'_> {
    fn clone(&self) -> Self {
        crate::instrumentation::record_deterministic_work(self.fields.len());
        Self {
            ty: self.ty,
            variant: self.variant,
            fields: self.fields.clone(),
        }
    }
}

impl<'d> ConstructorBuilder<'d> {
    pub(in crate::kernel) fn next_field(&self) -> Option<&'d AlgebraicValueType> {
        self.variant.fields.get(self.fields.len())
    }

    pub(in crate::kernel) fn push(
        &mut self,
        mut value: KernelTerm,
        require_class: impl FnOnce(
            &Pointer,
            &crate::kernel::effective_type::CAccessClass,
            &Pointer,
        ) -> Option<()>,
    ) -> Option<()> {
        crate::instrumentation::record_deterministic_work(1);
        let expected = self.next_field()?;
        match (expected, value.ty()) {
            (AlgebraicValueType::Integer, KernelType::Integer) => {}
            (AlgebraicValueType::Program(ty), actual)
                if KernelType::Program(*ty).accepts_operand(actual) => {}
            (AlgebraicValueType::ObjectPointer(ty, class), KernelType::Program(actual))
                if ty == actual =>
            {
                // The caller can require the domain of the original pointer
                // or register a recovery fact. It cannot replace the field.
                let pointer = value.pointer_payload()?;
                if !pointer.supports_object_class(class) {
                    let original = pointer.export().ok()?;
                    if original.object_type_evidence().is_some() {
                        return None;
                    }
                    let refined = original.clone().with_object_class(Some(class.clone()));
                    require_class(&original, class, &refined)?;
                    value = value.refined_pointer_argument(&refined);
                }
            }
            (
                AlgebraicValueType::Application(_) | AlgebraicValueType::Parameter(_),
                KernelType::Algebraic(actual),
            ) if self.ty.resolve_nested_type(expected).as_ref() == Some(actual) => {}
            _ => return None,
        }
        self.fields.push(value);
        Some(())
    }

    pub(in crate::kernel) fn finish(self) -> Option<KernelConstructor> {
        (self.fields.len() == self.variant.fields.len()).then(|| {
            KernelConstructor(ConstructorParts {
                algebraic_type: self.ty.clone(),
                variant: self.variant.name.clone(),
                fields: self.fields,
            })
        })
    }
}

impl KernelConstructor {
    pub(in crate::kernel) fn select<'d>(
        ty: &'d AlgebraicType,
        name: &str,
        arity: usize,
    ) -> Option<ConstructorBuilder<'d>> {
        let variant = ty.variant(name)?;
        if variant.fields.len() != arity {
            return None;
        }
        Some(ConstructorBuilder {
            ty,
            variant,
            fields: Vec::with_capacity(arity),
        })
    }

    /// Import is also used to read deliberately malformed external payloads.
    /// This does not authorize a reduction of such a payload.
    pub(super) fn imported(
        algebraic_type: AlgebraicType,
        variant: String,
        fields: Vec<KernelTerm>,
    ) -> Self {
        Self(ConstructorParts {
            algebraic_type,
            variant,
            fields,
        })
    }

    #[cfg(test)]
    pub(crate) fn fixture(
        algebraic_type: AlgebraicType,
        variant: String,
        fields: Vec<KernelTerm>,
    ) -> Self {
        Self::imported(algebraic_type, variant, fields)
    }

    pub(in crate::kernel) fn with_fields(&self, fields: Vec<KernelTerm>) -> Option<Self> {
        if fields.len() != self.fields.len() {
            return None;
        }
        let schema = std::cell::OnceCell::new();
        for (i, (original, value)) in self.fields.iter().zip(&fields).enumerate() {
            if original.ty() != value.ty() {
                return None;
            }
            if matches!(value.ty(), KernelType::Program(ty) if ty.is_object_pointer()) {
                let declaration = schema.get_or_init(|| self.checked_schema()).as_ref()?;
                if let AlgebraicValueType::ObjectPointer(_, class) = &declaration.fields[i]
                    && !value
                        .pointer_payload()
                        .is_some_and(|ptr| ptr.supports_object_class(class))
                {
                    return None;
                }
            }
        }
        Some(self.rebuild(fields))
    }

    /// Map the fields to equality keys, preserving each slot's type.
    /// Pointer observations compare by storage. The first live producer of
    /// the same key can carry different access evidence, so its payload
    /// cannot authorize a substitution. The written fields stay on `self`.
    pub(in crate::kernel::primitives) fn observation_identity(
        &self,
        observe: impl Fn(&KernelTerm) -> KernelTerm,
    ) -> KernelTerm {
        let fields = self
            .fields
            .iter()
            .map(|field| {
                let key = observe(field);
                assert_eq!(key.ty(), field.ty(), "type-preserving field observation");
                key
            })
            .collect();
        self.rebuild(fields).into_term()
    }

    fn rebuild(&self, fields: Vec<KernelTerm>) -> Self {
        Self(ConstructorParts {
            algebraic_type: self.algebraic_type.clone(),
            variant: self.variant.clone(),
            fields,
        })
    }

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
        let schema = self.algebraic_type.variant(&self.variant)?;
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
    #[test]
    fn a_constructor_consumes_only_fields_of_its_selected_definition() {
        let _session = crate::kernel::VerificationSession::enter();
        let wrap = datatype();
        assert!(KernelConstructor::select(&wrap, "Missing", 1).is_none());
        assert!(KernelConstructor::select(&wrap, "Box", 0).is_none());
        let integer = KernelTerm::integer_literal(3.into());
        let word = KernelTerm::int32_literal(3);
        let mut builder = KernelConstructor::select(&wrap, "Box", 1).unwrap();
        assert!(builder.clone().finish().is_none());
        assert!(builder.push(word.clone(), |_, _, _| None).is_none());
        builder.push(integer.clone(), |_, _, _| None).unwrap();
        assert!(builder.push(integer.clone(), |_, _, _| None).is_none());
        let constructor = builder.finish().unwrap();
        assert!(constructor.with_fields(vec![word]).is_none());
        assert!(constructor.with_fields(vec![]).is_none());
        assert!(constructor.with_fields(vec![integer]).is_some());

        let parent = AlgebraicType::with_imports(
            "Outer".into(),
            vec![],
            vec![AlgebraicVariantType {
                name: "Outer".into(),
                fields: vec![wrap.value_type()],
            }]
            .into(),
            [wrap.clone()],
        )
        .unwrap();
        let impostor = AlgebraicType::single(
            "Box".into(),
            vec![],
            vec![AlgebraicVariantType {
                name: "Empty".into(),
                fields: vec![],
            }]
            .into(),
        )
        .unwrap();
        assert_eq!(impostor.value_type(), wrap.value_type());
        let mut outer = KernelConstructor::select(&parent, "Outer", 1).unwrap();
        let forged = KernelTerm::variable(KernelType::Algebraic(impostor), Variable(129));
        assert!(outer.push(forged, |_, _, _| None).is_none());
        outer.push(constructor.into_term(), |_, _, _| None).unwrap();
        assert!(outer.finish().is_some());
    }

    #[test]
    fn supplying_or_rewriting_a_pointer_field_preserves_its_original_class() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let ty = ProgramType::Int32.ptr();
        let wrapper = AlgebraicType::single(
            "Ref".into(),
            vec![],
            vec![AlgebraicVariantType {
                name: "Ref".into(),
                fields: vec![AlgebraicValueType::ObjectPointer(ty, class.clone())],
            }]
            .into(),
        )
        .unwrap();
        let mut builder = KernelConstructor::select(&wrapper, "Ref", 1).unwrap();
        let raw = ProgramValue::typed_pointer(Address::symbolic(Variable(128)), ty);
        let mut import = KernelTermImport::default();
        let plain = import.program_value(&raw);
        let typed =
            import.program_value(&raw.clone().with_pointer_object_class(Some(class.clone())));
        let other = CAccessClass::Scalar(CScalarClass::Long);
        let conflict = import.program_value(&raw.clone().with_pointer_object_class(Some(other)));
        assert!(
            builder
                .push(conflict, |_, _, _| panic!(
                    "cannot replace a different class"
                ))
                .is_none()
        );
        assert!(builder.push(plain.clone(), |_, _, _| None).is_none());
        builder
            .push(plain.clone(), |original, required, refined| {
                assert_eq!(&ProgramValue::Pointer(original.clone()), &raw);
                assert_eq!(required, &class);
                assert_eq!(refined.address(), original.address());
                assert!(refined.supports_object_class(required));
                Some(())
            })
            .unwrap();
        let checked = builder.finish().unwrap();
        // Observe an unqualified producer of the same address first. The
        // process-wide key can be live in another verifier session.
        let key = KernelTerm::observe_pointer_argument(&plain);
        assert_eq!(KernelTerm::observe_pointer_argument(&typed), key);
        let retained = checked.clone().into_term();
        let observed =
            crate::kernel::primitives::integer::observation_identity::normalize(&retained);
        let KernelTermNode::Constructor(identity) = observed.node() else {
            panic!("constructor observation");
        };
        assert_eq!(identity.fields, [key]);
        assert_eq!(observed.ty(), retained.ty());
        assert_eq!(checked.fields.as_slice(), std::slice::from_ref(&typed));
        assert!(checked.with_fields(vec![plain]).is_none());
        assert!(checked.with_fields(vec![typed]).is_some());
    }

    #[test]
    fn repeated_pointer_matches_share_an_address_and_keep_their_own_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::Int32.ptr();
        let input = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let scrutinee = KernelTermImport::default().algebraic(&input);
        let project = |name: &str, width: Option<u32>| {
            let variable = ty.symbolic_binding(Variable(712)).unwrap();
            let binding = KernelTermImport::default().program_value(&variable);
            let body = match width {
                None => binding.clone(),
                Some(width) => {
                    let pointer = binding
                        .pointer_payload()
                        .unwrap()
                        .with_subobject_width(width);
                    KernelTerm::shared_pointer_value(pointer)
                }
            };
            let term = KernelMatch::test_arm(
                scrutinee.clone(),
                vec![binding],
                BindingNames::written(&[name.to_owned()]),
                body,
            )
            .into_term();
            PointerMatch::new(term).pointer().address().clone()
        };
        let left = project("p", None);
        let right = project("q", None);
        assert_ne!(left.shared(), right.shared());
        assert_eq!(left, right);
        assert_eq!(left.cmp(&right), std::cmp::Ordering::Equal);
        assert_eq!(left.block().observation(), right.block().observation());
        assert_eq!(format!("{left:?}"), format!("{right:?}"));
        assert_ne!(project("p", Some(4)), project("p", Some(8)));
    }

    #[test]
    fn match_formation_and_scoped_rewriting_preserve_arm_types() {
        let _session = crate::kernel::VerificationSession::enter();
        let input = KernelTermImport::default().algebraic(&scrutinee());
        let arm = KernelMatchArm {
            variant: "Box".into(),
            bindings: vec![KernelTerm::variable(KernelType::Integer, Variable(70))],
            binding_names: names(),
        };
        let integer = KernelTerm::integer_literal(5.into());
        assert!(KernelMatch::from_selected_arms(input.clone(), vec![]).is_err());
        let matched =
            KernelMatch::from_selected_arms(input.clone(), vec![(arm.clone(), integer.clone())])
                .unwrap();
        assert_eq!(matched.result_type, KernelType::Integer);
        let word = KernelTerm::int32_literal(3);
        assert!(matched.with_scrutinee(word.clone()).is_none());
        assert!(matched.rewritten(input.clone(), vec![]).is_none());
        assert!(
            matched
                .rewritten(input.clone(), vec![(arm.clone(), word.clone())])
                .is_none()
        );
        let mut wrong = arm.clone();
        wrong.bindings[0] = word;
        assert!(
            matched
                .rewritten(input.clone(), vec![(wrong, integer.clone())])
                .is_none()
        );
        let mut fresh = arm;
        fresh.bindings[0] = KernelTerm::variable(KernelType::Integer, Variable(71));
        assert!(matched.rewritten(input, vec![(fresh, integer)]).is_some());
    }

    fn datatype() -> AlgebraicType {
        let key = AlgebraicValueType::application("Box".into(), vec![]);
        let variants: Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Box".into(),
            fields: vec![AlgebraicValueType::Integer],
        }]
        .into();
        AlgebraicType::test_definition(key, variants)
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
        wrong_schema.algebraic_type = AlgebraicType::fixture(
            "Missing".into(),
            wrong_schema.algebraic_type.arguments().to_vec(),
            wrong_schema.algebraic_type.shared_variants(),
            wrong_schema.algebraic_type.schemas.clone(),
        );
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
        let mut import = KernelTermImport::default();
        let body = crate::kernel::test_terms::machine_variable(MachineIntegerType::Int32, variable);
        let arm = KernelMatchArm::import(&mut import, "Arm", &bindings, body, &names());
        let matched = KernelMatch::fixture(
            KernelType::Program(ProgramType::Int32),
            import.algebraic(&scrutinee),
            vec![arm],
        )
        .unwrap();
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
            let machine_outputs = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let fields = vec![AlgebraicValue::Program(format.symbolic_value(variable))];
            let slot = WrittenWordSlot::fixture_nested_matches(
                (0..16).map(|_| (scrutinee.clone(), "Arm", fields.clone(), names())),
                crate::kernel::test_terms::machine_variable(format, variable),
            );
            let input = KernelTerm::from_written_word_slot(format, slot);
            let mut import = KernelTermImport::for_exact_field_inputs();
            let imported = import.open_machine_input(format, &input);
            let expected_scrutinee = import.algebraic(&scrutinee);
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
                    assert_eq!(matched.arguments[0], expected_scrutinee);
                    assert_eq!(matched.arms.len(), 1);
                    assert_eq!(matched.arms[0].variant, "Arm");
                    assert_eq!(
                        matched.arms[0]
                            .export_bindings(&mut KernelTermExport::default())
                            .unwrap(),
                        fields
                    );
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
                        .expect("exact wide declaration");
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
            assert_eq!(roots[0], roots[1]);
            assert!(!input.has_exported_machine_leaf());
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
        KernelMatch::fixture(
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

    fn numeric_match_input(format: MachineIntegerType, body: KernelTerm) -> KernelTerm {
        let slot = WrittenWordSlot::fixture_match_arm(
            scrutinee(),
            "Box",
            binding(),
            names(),
            body.with_machine_observation_type(format),
        );
        KernelTerm::from_written_word_slot(format, slot)
    }

    #[test]
    fn numeric_match_roots_preserve_observation_identity_and_typed_arms() {
        use crate::kernel::test_terms as t;
        let _session = crate::kernel::VerificationSession::enter();
        let body = t::int32_add(t::int32_variable(991981), t::int32_literal(1));
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let exports = KernelTermExport::machine_export_count();
            let a = numeric_match(format, body.clone()).into_term();
            let input = numeric_match_input(format, body.clone());
            let b = KernelTermImport::default().open_machine_input(format, &input);
            assert!(matches!(a.node(), KernelTermNode::Match(_)));
            assert_eq!(a, b);
            let observed = SharedMachineIntegerTerm::observe_shared(format, a.clone()).unwrap();
            assert_eq!(
                observed,
                SharedMachineIntegerTerm::observe_shared(format, b.clone()).unwrap()
            );
            assert_eq!(
                observed,
                SharedMachineIntegerTerm::from_retained_input(format, &input).unwrap()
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
                SharedMachineIntegerTerm::from_retained_input(other, &input).unwrap()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!input.has_exported_machine_leaf());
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
                let input = numeric_match_input(format, body.clone());
                let root = numeric_match(format, body).into_term();
                let exports = KernelTermExport::machine_export_count();
                let observed = SharedMachineIntegerTerm::observe_shared(format, root.clone())
                    .expect("opaque arm leaves fit arithmetic storage");
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let imported = KernelTermImport::default().open_machine_input(format, &input);
                assert!(crate::kernel::shared_machine_syntax_equal(&root, &imported));
                assert_eq!(
                    observed,
                    SharedMachineIntegerTerm::from_retained_input(format, &input).unwrap()
                );
                assert!(!input.has_exported_machine_leaf());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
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
        let exports = KernelTermExport::machine_export_count();
        let root = numeric_match(format, call.clone()).into_term();
        let input = numeric_match_input(format, call);
        let observed = SharedMachineIntegerTerm::observe_shared(format, root).unwrap();
        let arithmetic = KernelTermImport::default()
            .import_written_operator(
                &input,
                format,
                written_unary::WrittenOperatorImport::Arithmetic,
            )
            .unwrap();
        let imported =
            SharedMachineIntegerTerm::arithmetic_observation(format, arithmetic).unwrap();
        assert_eq!(observed, imported);
        assert_eq!(
            observed,
            SharedMachineIntegerTerm::from_retained_input(format, &input).unwrap()
        );
        assert!(!input.has_exported_machine_leaf());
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
        let root = common.clone().into_term();
        let before = crate::omt_census::conversion_count();
        let key = root.integer_exact_key().unwrap();
        assert_eq!(crate::omt_census::conversion_count(), before);
        assert!(!root.has_cached_native_argument());
        assert_eq!(key, integer.shallow_key());
        assert_eq!(common.arms[0].bindings[0].ty(), &KernelType::Integer);
        assert_eq!(common.arms[0].binding_names.get(0), Some("field"));
        assert_eq!(common.export_integer(&mut export).unwrap(), integer);
        assert!(crate::kernel::StoredMachineTerm::from_root(common.into_term()).is_none());
        let exports = KernelTermExport::machine_export_count();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let body = crate::kernel::test_terms::int32_literal(7);
            let expected = numeric_match(format, body.clone()).into_term();
            let input = numeric_match_input(format, body);
            let restored = import.open_machine_input(format, &input);
            let KernelTermNode::Match(common) = restored.node() else {
                panic!("machine match")
            };
            assert_eq!(common.arms[0].binding_names.get(0), Some("field"));
            assert_eq!(
                common.arms[0].export_bindings(&mut export).unwrap(),
                binding()
            );
            assert_eq!(
                common.arguments[1].ty(),
                &KernelType::Program(format.program_type())
            );
            assert!(common.export_integer(&mut export).is_err());
            assert_eq!(restored, expected);
            assert!(!input.has_exported_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);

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
        let common = KernelMatch::fixture(KernelType::Integer, scrutinee.clone(), arms).unwrap();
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
            KernelMatch::fixture(
                KernelType::Integer,
                scrutinee,
                vec![arm("Box", KernelType::Program(ProgramType::Int32))]
            )
            .is_err()
        );
        assert!(
            KernelMatch::fixture(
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

#[cfg(any(test, feature = "test-support"))]
impl KernelMatch {
    /// The single variant declared by `test_scrutinee`. Accept a variable
    /// or a constructor so tests can change only the selected scrutinee.
    pub fn test_arm(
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
        Self::assemble(body.ty().clone(), scrutinee, vec![(arm, body)]).unwrap()
    }

    /// A program Boolean match can contain either a logical condition or a raw byte.
    pub fn test_boolean(body: ProgramValue) -> (KernelTerm, ProgramValue) {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let scrutinee = import.algebraic(&Self::test_scrutinee(Vec::new()));
        let body = import.argument(&PureFunctionArgument::from(body));
        let arm = KernelMatchArm {
            variant: "Arm".into(),
            bindings: Vec::new(),
            binding_names: Default::default(),
        };
        let root = Self::assemble(
            KernelType::Program(ProgramType::Bool),
            scrutinee,
            vec![(arm, body)],
        )
        .unwrap()
        .into_term();
        let value = ProgramValue::Bool(RetainedBool::from_control_flow(&root).unwrap());
        (root, value)
    }

    pub fn test_scrutinee(fields: Vec<AlgebraicValueType>) -> AlgebraicTerm {
        let key = AlgebraicValueType::application("MatchScope".into(), vec![]);
        let variants: Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Arm".into(),
            fields,
        }]
        .into();
        AlgebraicTerm {
            algebraic_type: AlgebraicType::test_definition(key, variants),
            node: AlgebraicTermNode::Variable(Variable(991900)),
        }
    }
}
