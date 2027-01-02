//! Elaboration's type queries, apart from the lowerer
//! (`design/typed-surface.md`). An `Elaborator` reads the declarations, the
//! specification definitions, the recorded states and a typing environment,
//! and nothing that lowering builds, so elaboration can be run without
//! lowering. The lowerer builds one for each query and delegates to it.
//! Names at another program point (`old(..)`, `at(..)`) are typed in the
//! scope there, which the outer `TypeScope` builds from the inputs here.
use super::*;

/// The parser cannot yet resolve a dereference or a named field through
/// a proof binding introduced by a step. Its type is known here, also
/// when the binding has been substituted by its typed pointer value.
pub(super) struct RecordRead<'a> {
    pointer: &'a ProgramExpression,
    records: crate::surface::struct_values::RecordValues<'a>,
    record: &'a str,
    field: Option<&'a str>,
}

impl RecordRead<'_> {
    fn value_type(&self) -> Option<InterfaceType> {
        let layout = &self.records.layouts[self.record];
        Some(match self.field {
            Some(name) => layout.field(name)?.interface_type(),
            None => InterfaceType::Parameter(layout.product()?.value_type),
        })
    }

    pub(super) fn expression(&self) -> Result<SyntaxTerm, String> {
        let place = SyntaxTerm::ProgramExpression(self.pointer.clone());
        if let Some(name) = self.field {
            let field = self.records.layouts[self.record]
                .field(name)
                .ok_or_else(|| format!("unknown record field `{name}`"))?;
            return crate::surface::parser::record_field_read(&place, name, field);
        }
        self.records.read(place, self.record)
    }
}

#[derive(Clone)]
pub(super) struct Elaborator<'a> {
    pub(super) declarations: Declarations<'a>,
    pub(super) definitions: SpecDefinitions<'a>,
    pub(super) retained_states: Option<&'a RecordedStates>,
    /// The names a capture reads, which a scope at a recorded state binds.
    pub(super) capture_referenced_names: Option<Arc<BTreeSet<String>>>,
    /// The last generic instantiation that failed to infer its types. The
    /// lowerer reads it to tell a type error from another failure.
    pub(super) type_inference_failure: std::cell::RefCell<Option<String>>,
}

impl<'a> AnnotationLowerer<'a> {
    /// The lowerer's elaboration queries, as a value independent of it.
    pub(super) fn elaborator(&self) -> Elaborator<'a> {
        Elaborator {
            declarations: self.declarations(),
            definitions: self.spec_definitions,
            retained_states: self.retained_states,
            capture_referenced_names: self.capture_referenced_names.clone(),
            type_inference_failure: std::cell::RefCell::new(None),
        }
    }

    /// Run `elaborate` on the lowerer's `Elaborator`, keeping the type
    /// inference failure it records, as lowering recorded its own.
    pub(super) fn with_elaborator<T>(&mut self, elaborate: impl FnOnce(&Elaborator<'_>) -> T) -> T {
        let elaborator = self.elaborator();
        let result = elaborate(&elaborator);
        if let Some(failure) = elaborator.type_inference_failure.take() {
            self.type_inference_failure = Some(failure);
        }
        result
    }
}

impl<'a> Elaborator<'a> {
    /// An `Elaborator` for `function`'s contract, from its declarations
    /// alone, with no lowerer and no kernel state.
    /// The function's source layout, where the declarations read the
    /// function's statements.
    pub(super) fn statement_layout(
        &self,
    ) -> Option<&crate::surface::lowering::SourceExecutionLayout> {
        self.declarations.statement_declarations.as_ref()?.layout()
    }

    pub(super) fn of_function(
        function: &'a crate::languages::interface::ImportedFunction,
        definitions: SpecDefinitions<'a>,
    ) -> Self {
        Self::of_function_with_layout(function, definitions, None)
    }

    pub(super) fn of_function_with_layout(
        function: &'a crate::languages::interface::ImportedFunction,
        definitions: SpecDefinitions<'a>,
        source_layout: Option<&crate::surface::lowering::SourceExecutionLayout>,
    ) -> Self {
        Elaborator {
            declarations: Declarations::of_function_with_layout(function, source_layout),
            definitions,
            retained_states: None,
            capture_referenced_names: None,
            type_inference_failure: Default::default(),
        }
    }
}

/// Debug builds: the Surface stored for a clause refines what elaborating
/// the clause where it is lowered gives (`SurfaceProposition::refines`):
/// where both type a construct they agree, and the stored Surface may type
/// what the lowering context, knowing less, could not
/// (`design/typed-surface.md`).
#[cfg(debug_assertions)]
pub(super) fn check_stored_elaboration(
    lowerer: &AnnotationLowerer<'_>,
    stored: &SurfaceProposition,
    proposition: &SyntaxProposition,
    context: &SpecElaborationContext,
) {
    crate::instrumentation::uncharged_debug_check(|| {
        let here = lowerer
            .elaborator()
            .elaborate_proposition(proposition, &TypingEnvironment::of(context));
        assert!(
            stored.refines(&here),
            "clause `{proposition:?}`: its stored Surface does not refine what elaborating it here gives\n stored: {stored:?}\n   here: {here:?}"
        );
    });
}

impl Elaborator<'_> {
    pub(super) fn record_type_inference_failure(&self, message: &str) {
        *self.type_inference_failure.borrow_mut() = Some(message.to_string());
    }

    /// What a scope at another program point is built from.
    pub(super) fn point_inputs(&self) -> PointInputs<'_> {
        PointInputs {
            entry_values: &self.declarations.entry_values,
            entry_state: self.declarations.entry_state,
            current_state: self.declarations.local_type_state,
            retained_states: self.retained_states,
            capture_referenced_names: self.capture_referenced_names.as_deref(),
        }
    }

    pub(super) fn program_name_type(
        &self,
        name: impl Into<crate::kernel::BindingName>,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        self.declarations.program_name_type(name, typing)
    }

    /// A qualified program name and the contract return value have
    /// distinct declarations, even when both are spelled `result`.
    pub(super) fn qualified_program_type(
        &self,
        name: &str,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickType> {
        if !typing.hides_declarations()
            && let Some(ty) = self.declarations.c_variable_type(name, typing.read_point())
        {
            return Some(ClickType::Program(InterfaceType::from(ty)));
        }
        typing.qualified_program_type(name)
    }

    pub(super) fn contract_result_type(
        &self,
        name: &str,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickType> {
        (name == "result"
            && typing.contract_result_in_scope()
            && !typing.declares(name)
            && self.declarations.result_type != ProgramType::Void)
            .then(|| ClickType::Program(InterfaceType::from(self.declarations.result_type)))
    }

    pub(super) fn program_expression_array_element_type(
        &self,
        expression: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        self.declarations
            .program_expression_array_element_type(expression, typing)
    }

    pub(super) fn contract_expression_is_integer(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        if crate::surface::validation::deep_add_operands(expression).is_some_and(|mut operands| {
            operands.all(|term| matches!(term, SyntaxTerm::IntegerLiteral(_)))
        }) {
            return false;
        }
        self.contract_expression_click_type(expression, typing)
            .is_some_and(|click_type| click_type == ClickType::Integer)
    }

    pub(super) fn let_body_typing<'env>(
        &self,
        name: &SurfaceBinder,
        declared: Option<&ClickType>,
        value: &SyntaxTerm,
        typing: &TypingEnvironment<'env>,
    ) -> TypingEnvironment<'env> {
        let ty = self
            .let_binding_type(declared, value, typing)
            .ok()
            .flatten();
        typing.with_local_type(name, ty)
    }

    /// Infer the result kind needed when choosing between the C and Integer
    /// lowering paths.  Surface validation already checks algebraic match
    /// arms against their datatype schema, but the fixed-state lowerer does
    /// not retain that result type in the syntax tree.  Recover it here so a
    /// match whose arms return an Integer binding is still recognized when
    /// the other comparison operand is an untyped numeral.
    pub(super) fn contract_expression_click_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickType> {
        if let Some(id) = expression.generated_binder() {
            return typing.binding_click_type(&id);
        }
        // A model field of an instance a call's region names has the type its
        // instance's schema declares.
        if let Some(view) = resolve_region_instance_read(self.retained_states, expression) {
            return view.ok()?.click_type;
        }

        if let Some(read) = self.record_read(expression, typing) {
            let ty = read.value_type()?;
            return if read.field.is_none() {
                AlgebraicTypeApplication::of_enum_interface_type(ty).map(ClickType::Algebraic)
            } else {
                Some(ClickType::Program(ty))
            };
        }
        match expression {
            SyntaxTerm::MachineContext(ty, _) => Some(machine_context::rigid_type(*ty)),
            SyntaxTerm::IntegerContext(_) => Some(ClickType::Integer),
            // The destination of an explicit pointer cast survives a
            // lexical binding and a change of observation point.
            SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(shape),
                ..
            } if shape.target_type.is_pointer() => {
                Some(ClickType::Program(InterfaceType::from(shape.target_type)))
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Cast { target_type, .. })
                if target_type.is_pointer() =>
            {
                Some(ClickType::Program(InterfaceType::from(*target_type)))
            }
            // A Rust slice's components: its length and its data pointer
            // (`design/rust-slice-values.md`, step 3b).
            SyntaxTerm::ProgramExpression(ProgramExpression::SliceLength(_)) => {
                Some(ClickType::Program(InterfaceType::UInt64(
                    crate::languages::c::syntax::LongRank::Long,
                )))
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::SliceData(slice)) => {
                match self.declarations.slice_expression_type(slice, typing)? {
                    element @ ProgramType::Pointer(
                        interned!(ProgramType::Slice(_) | ProgramType::Str),
                    ) => Some(ClickType::Program(InterfaceType::from(
                        element.slice_data_type(),
                    ))),
                    _ => None,
                }
            }

            SyntaxTerm::Lambda {
                parameters, result, ..
            } => Some(lambdas::signature(parameters, result)),
            SyntaxTerm::Apply { function, .. } => {
                match self.contract_expression_click_type(function, typing)? {
                    ClickType::Function { result, .. } => Some(*result),
                    _ => None,
                }
            }

            SyntaxTerm::ResourceField(access) => access.click_type.clone(),
            // A subscript removes exactly one layer. In particular, naming
            // old(out[0]) for a T** preserves the inner pointer to T.
            SyntaxTerm::Index(base, _) => {
                let element = match self.contract_expression_click_type(base, typing) {
                    Some(ty) => ty.interface_type()?.subscript_type()?,
                    // Program objects may have a declaration without a Click
                    // binding. Use the same element type as the read itself.
                    None => InterfaceType::from(self.contract_pointer_element_type(base, typing)?),
                };
                Some(ClickType::Program(element))
            }
            // A field read has the type its declaration gives the field.
            SyntaxTerm::Field {
                field_type: Some(field_type),
                ..
            } => Some(ClickType::Program(*field_type)),
            SyntaxTerm::IntegerLiteral(_) => None,
            SyntaxTerm::Binding(name) => typing.binding_click_type(name),
            SyntaxTerm::Package { form, .. } => Some(ClickType::Algebraic(form.result())),
            SyntaxTerm::TypeValue(_) | SyntaxTerm::TypeOf(_) => Some(ClickType::type_value()),
            SyntaxTerm::AlgebraicVariable { algebraic_type, .. }
            | SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
                Some(ClickType::Algebraic(algebraic_type.clone()))
            }
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.contract_expression_click_type(inner, typing),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                let left = self.contract_expression_click_type(left, typing);
                let right = self.contract_expression_click_type(right, typing);
                if left == Some(ClickType::Integer) || right == Some(ClickType::Integer) {
                    Some(ClickType::Integer)
                } else {
                    left.or(right)
                }
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
                ..
            } => {
                // The index carrier and accumulator carrier are independent.
                // In particular, an Int32 index can feed a C array load while
                // `to_integer(...)` makes the accumulator mathematical.  A
                // fold's result follows the accumulator/body type; the
                // endpoint type only selects the item carrier in the body.
                let start_type = self.contract_expression_click_type(start, typing);
                let end_type = self.contract_expression_click_type(end, typing);
                let initial_type = self.contract_expression_click_type(initial, typing);
                let (accumulator_type, item_type) = integer_inference::fold_binders(
                    start_type,
                    end_type,
                    initial_type == Some(ClickType::Integer),
                );
                // A literal alone can still take its type from the other
                // branch of an enclosing conditional.
                let accumulator_type = if accumulator_type == ClickType::Integer {
                    Some(ClickType::Integer)
                } else {
                    initial_type
                };
                let inner = typing
                    .with_local_type(accumulator, accumulator_type.clone())
                    .with_declared(item, item_type);
                let body_type = self.contract_expression_click_type(body, &inner);
                if accumulator_type == Some(ClickType::Integer)
                    || body_type == Some(ClickType::Integer)
                {
                    Some(ClickType::Integer)
                } else {
                    accumulator_type.or(body_type)
                }
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self
                .contract_result_type(name, typing)
                .or_else(|| typing.binding_click_type(name)),
            // An integer C variable the front end resolved to its declaration
            // has the type that declaration recorded. (An aggregate's
            // binding records its storage carrier, not a value type.)
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name))
                if name.unresolved_name().is_none()
                    && name.program_type().is_some_and(|ty| {
                        crate::kernel::MachineIntegerType::from_program_type(ty).is_some()
                    }) =>
            {
                name.program_type()
                    .map(InterfaceType::from)
                    .map(ClickType::Program)
            }
            SyntaxTerm::ProgramBinding(name) => self.qualified_program_type(name, typing),
            // A slice a Rust call returned is of its slice type
            // (`design/rust-slice-values.md`, step 3c-i), so `slice::len(R)`
            // and `slice::as_ptr(R)` infer their element.
            SyntaxTerm::RegionResult(region) => match self
                .retained_states?
                .region_result_value_at(region, typing.call_result_point())
                .ok()?
                .value()
                .pointer()
            {
                Some(pointer) if pointer.is_wide() => match pointer.program_type() {
                    element @ ProgramType::Pointer(
                        interned!(ProgramType::Slice(_) | ProgramType::Str),
                    ) => Some(ClickType::Program(InterfaceType::from(element))),
                    _ => None,
                },
                _ => None,
            },
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let inner = self.let_body_typing(name, click_type.as_ref(), value, typing);
                self.contract_expression_click_type(body, &inner)
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let algebraic_type = self.match_scrutinee_type(scrutinee, typing)?;
                let mut result_type = None;
                let mut has_contextual_literal = false;
                for arm in arms {
                    crate::instrumentation::record_deterministic_work(1);
                    let variant = algebraic_type.variant(&arm.variant)?;
                    if arm.bindings.len() != variant.fields.len() {
                        return None;
                    }
                    let inner =
                        typing.with_pattern(&algebraic_type, &arm.bindings, &variant.fields);
                    // An all-literal match still needs a result type.
                    if integer_inference::literal_across_states(&arm.body) {
                        has_contextual_literal = true;
                        continue;
                    }
                    let arm_type = self.infer_value_type(&arm.body, &inner).ok()??;
                    if let Some(previous) = &result_type
                        && previous != &arm_type
                    {
                        return None;
                    }
                    result_type = Some(arm_type);
                }
                if has_contextual_literal
                    && !matches!(
                        result_type.as_ref(),
                        Some(ClickType::Integer) | Some(ClickType::Program(_))
                    )
                {
                    return None;
                }
                result_type
            }
            // An Integer conditional: Integer branches, or one Integer branch
            // and a contextual one (an unsuffixed numeral, or a term of only
            // numerals such as a fold from `0`), which takes its type, as in
            // arithmetic above. Validation has refused an Integer branch
            // beside a C one. A match also needs the algebraic type shared
            // by its scrutinee's arms. Leave C conversions to C lowering.
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                let then_type = self.contract_expression_click_type(then_branch, typing);
                let else_type = self.contract_expression_click_type(else_branch, typing);
                if matches!(then_type, Some(ClickType::Algebraic(_))) && then_type == else_type {
                    return then_type;
                }
                let integer_or_contextual = |branch_type: &Option<ClickType>| {
                    matches!(branch_type, None | Some(ClickType::Integer))
                };
                ((then_type == Some(ClickType::Integer) || else_type == Some(ClickType::Integer))
                    && integer_or_contextual(&then_type)
                    && integer_or_contextual(&else_type))
                .then_some(ClickType::Integer)
            }
            SyntaxTerm::Call { name, .. }
                if name == "to_integer" || is_integer_truncation(name) =>
            {
                Some(ClickType::Integer)
            }
            // The built-in conversion of an Integer to a natural number.
            SyntaxTerm::Call { name, arguments } if name == "to_nat" && arguments.len() == 1 => {
                Some(ClickType::Algebraic(
                    crate::surface::AlgebraicTypeApplication::concrete("Nat"),
                ))
            }
            SyntaxTerm::Call { name, arguments } => {
                let function = self.definitions.functions.get(name)?;
                // Type parameters can occur inside the result as well as
                // at its root. A match needs the instantiated variant fields.
                self.call_result_type(function, arguments, typing).ok()
            }
            _ => None,
        }
    }

    /// Infer a match and elaborate its arms against the same variant fields.
    /// A Rust enum or tuple in program storage carries its algebraic type.
    pub(super) fn match_scrutinee_type(
        &self,
        scrutinee: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<crate::kernel::AlgebraicType> {
        if let Some(datatype) = typing.pattern_datatype(scrutinee) {
            return Some(datatype);
        }
        if let Some(ty) = self.enum_program_value_type(scrutinee, typing) {
            return Some(ty.algebraic_type());
        }
        let ClickType::Algebraic(application) =
            self.contract_expression_click_type(scrutinee, typing)?
        else {
            return None;
        };
        if application.rigid {
            return None;
        }
        algebraic_kernel_type(self.definitions.functions, &application).ok()
    }

    /// The enum type held by a parameter, local or result binding.
    fn enum_program_name_type(
        &self,
        name: impl Into<crate::kernel::BindingName>,
        typing: &TypingEnvironment<'_>,
    ) -> Option<crate::kernel::TypeParameterName> {
        match self.program_name_type(name, typing)? {
            ProgramType::Parameter(enum_type) if crate::surface::holds_spec_value(enum_type) => {
                Some(enum_type)
            }
            _ => None,
        }
    }

    fn loaded_type(
        &self,
        pointer: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        match pointer {
            ProgramExpression::Variable(name) => typing
                .proof_local_pointee_type(name)
                .or_else(|| typing.bound_pointer_pointee_type(name))
                .or_else(|| self.program_name_type(name, typing)?.pointee_type()),
            _ => self.program_expression_array_element_type(pointer, typing),
        }
    }

    pub(super) fn record_read<'b>(
        &'b self,
        expression: &'b SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<RecordRead<'b>> {
        let (pointer, field) = match expression {
            SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer)) => (pointer, None),
            SyntaxTerm::Field {
                field,
                field_type: None,
                lowered: ProgramExpression::Load(pointer),
                ..
            } => (pointer, Some(field.as_str())),
            _ => return None,
        };
        let name = self.loaded_type(pointer, typing)?.struct_name()?;
        crate::instrumentation::record_deterministic_work(1);
        let layouts = self.definitions.resources?.struct_layouts();
        layouts.get(name)?.product()?;
        Some(RecordRead {
            pointer,
            records: crate::surface::struct_values::RecordValues {
                layouts,
                types: &self.definitions.functions.algebraic_type_definitions,
            },
            record: name,
            field,
        })
    }

    /// The enum or library value type named by a program binding or read.
    pub(super) fn enum_program_value_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<crate::kernel::TypeParameterName> {
        if let Some(read) = self.record_read(expression, typing) {
            return match read.value_type()? {
                InterfaceType::Parameter(ty) if crate::surface::holds_spec_value(ty) => Some(ty),
                _ => None,
            };
        }
        match expression {
            // A quantified payload can have the same spelling as a program
            // enum or collection. Use the binder's own type, just as the
            // native operand does. An explicit program::name bypasses it.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if typing.declares(name.as_str()) => {
                match typing.bound_enum_value_type(name.as_str())? {
                    ProgramType::Parameter(ty) if crate::surface::holds_spec_value(ty) => Some(ty),
                    _ => None,
                }
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self.enum_program_name_type(name.as_str(), typing),
            // The resolved result in a resource clause and a materialized
            // Rust constructor both have a declaration identity, even
            // when no source variable names their storage.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name @ (crate::kernel::BindingName::Local(_) | crate::kernel::BindingName::ContractResult),
            )) => self.enum_program_name_type(name, typing),
            // A load through a recorded result (including a step binder)
            // has the same pointee type as a native dereference.
            SyntaxTerm::CUnary {
                op: CUnaryOp::Load,
                operand,
            } => match self.pointee_element_type(operand, typing)? {
                ProgramType::Parameter(ty) if crate::surface::holds_spec_value(ty) => Some(ty),
                _ => None,
            },
            SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer)) => {
                let value_type = self.loaded_type(pointer, typing)?;
                match value_type {
                    ProgramType::Parameter(ty) if crate::surface::holds_spec_value(ty) => Some(ty),
                    _ => None,
                }
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad {
                value_type: ProgramType::Parameter(ty),
                ..
            })
            | SyntaxTerm::CUnary {
                op:
                    CUnaryOp::TypedLoad(crate::surface::TypedLoadShape {
                        value_type: ProgramType::Parameter(ty),
                        ..
                    }),
                ..
            }
            | SyntaxTerm::MemoryLoad {
                value_type: ProgramType::Parameter(ty),
                ..
            }
            | SyntaxTerm::Field {
                field_type: Some(InterfaceType::Parameter(ty)),
                ..
            }
            // A raised field of a local struct records its declared type
            // only in its load.
            | SyntaxTerm::Field {
                field_type: None,
                lowered:
                    ProgramExpression::TypedLoad {
                        value_type: ProgramType::Parameter(ty),
                        ..
                    },
                ..
            } if crate::surface::holds_spec_value(*ty) => Some(*ty),
            // A call's copied parameter has no declaration at the proof
            // site. Its layout gives a field the same carrier as the
            // corresponding read of the source record.
            SyntaxTerm::Field { field_type: None, .. } => {
                let ProgramType::Parameter(ty) = self.copied_parameter_read_type(expression)? else {
                    return None;
                };
                crate::surface::holds_spec_value(ty).then_some(ty)
            }
            SyntaxTerm::Old(inner) | SyntaxTerm::Exact(inner) => {
                self.enum_program_value_type(inner, typing)
            }
            // A saved read keeps its enum type. A call selector may
            // also change which program bindings the read names.
            SyntaxTerm::At { selector, expression } => {
                self.enum_program_value_type(expression, &typing.at_call(selector))
            }
            // A projection can be the scrutinee of another match.
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let projection = crate::surface::projections::Projection::of(arms)?;
                let input = self.match_scrutinee_type(scrutinee, typing)?;
                let ProgramType::Parameter(ty) = projection.result_type(&input)?
                else {
                    return None;
                };
                crate::surface::holds_spec_value(ty).then_some(ty)
            }
            // The enum value a call returned.
            SyntaxTerm::RegionResult(region) => {
                match self
                    .retained_states?
                    .region_result_value_at(region, typing.call_result_point())
                    .ok()?
                    .program_type()
                {
                    ProgramType::Parameter(enum_type) => {
                        crate::surface::holds_spec_value(enum_type).then_some(enum_type)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// A bare arithmetic operand can be a proof local or a let binding
    /// hiding a pointer parameter. Once its lexical type is an integer,
    /// looking for a stride by the same spelling would turn the sum or
    /// difference into pointer arithmetic. A qualified name instead uses
    /// the program's declaration, even under such a binder.
    fn arithmetic_name_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<InterfaceType> {
        match expression {
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => typing
                .program_binding_click_type(name)?
                .interface_type()
                .filter(|ty| ty.is_c_integer()),
            SyntaxTerm::ProgramBinding(name) => {
                self.qualified_program_type(name, typing)?.interface_type()
            }
            _ => None,
        }
    }

    fn matched_pointee(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = expression else {
            return None;
        };
        // A field selection can preserve the instantiated program type.
        // Otherwise the type comes from the arms under their own binders.
        if let Some(projection) = crate::surface::projections::Projection::of(arms) {
            return projection
                .result_type(&self.match_scrutinee_type(scrutinee, typing)?)?
                .pointee_type();
        }
        self.contract_expression_click_type(expression, typing)?
            .interface_type()?
            .to_kernel_type()
            .pointee_type()
    }

    pub(super) fn contract_pointer_element_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        // An Integer theorem parameter can shadow a pointer in the caller's
        // program bindings. Only an explicit program:: name sees past it.
        if let SyntaxTerm::Binding(name) = expression
            && typing.is_integer_binding(name)
        {
            return None;
        }
        if let Some(ty) = self.arithmetic_name_type(expression, typing) {
            return ty.to_kernel_type().subscript_type();
        }
        match expression {
            SyntaxTerm::AlgebraicMatch { .. } => self.matched_pointee(expression, typing),
            SyntaxTerm::MemoryLoad { value_type, .. } => value_type.subscript_type(),
            // Use the body's pointer rules in the binding's scope. A cast
            // supplies the stride of a saved raw read, and a generic call
            // such as slice.as_ptr() needs the receiver's element type.
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let inner = self.let_body_typing(name, click_type.as_ref(), value, typing);
                self.contract_pointer_element_type(body, &inner)
            }
            SyntaxTerm::ResourceField(access) => access
                .click_type
                .as_ref()?
                .interface_type()?
                .subscript_type()
                .map(InterfaceType::to_kernel_type),
            SyntaxTerm::CUnary { operand, op } => match op {
                CUnaryOp::Cast(shape) => shape.target_type.pointee_type(),
                CUnaryOp::PointerOffsetBytes(_) => {
                    self.contract_pointer_element_type(operand, typing)
                }
                CUnaryOp::TypedLoad(shape) => shape.value_type.subscript_type(),
                // `&e` points at a value of `e`'s type.
                CUnaryOp::AddressOf { .. } => contract_expression_as_program_expression(expression)
                    .and_then(|lowered| {
                        self.program_expression_array_element_type(&lowered, typing)
                    })
                    .or_else(|| {
                        let place = contract_expression_as_program_expression(operand)?;
                        self.program_expression_array_element_type(
                            &ProgramExpression::AddressOf(Box::new(place)),
                            typing,
                        )
                    }),
                _ => contract_expression_as_program_expression(expression).and_then(|lowered| {
                    self.program_expression_array_element_type(&lowered, typing)
                }),
            },
            SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => typing
                .bound_array_element_type(name)
                .or_else(|| typing.bound_pointer_pointee_type(name)),
            SyntaxTerm::QualifiedC {
                lowered: expression,
                ..
            }
            | SyntaxTerm::ProgramExpression(expression) => {
                self.program_expression_array_element_type(expression, typing)
            }
            SyntaxTerm::Field { lowered, .. } => self
                .program_expression_array_element_type(lowered, typing)
                .or_else(|| {
                    let (region, name, accesses) = region_parameter_read(expression)?;
                    let read = resolve_region_parameter_read(
                        self.retained_states,
                        region,
                        name,
                        &accesses,
                    )
                    .ok()?;
                    self.program_expression_array_element_type(&read, typing)
                }),
            SyntaxTerm::Old(expression)
            | SyntaxTerm::Exact(expression)
            | SyntaxTerm::At { expression, .. } => {
                self.contract_pointer_element_type(expression, typing)
            }
            SyntaxTerm::Add(left, right) => self
                .contract_pointer_element_type(left, typing)
                .or_else(|| self.contract_pointer_element_type(right, typing)),
            // A pointer minus a pointer is their element distance, an integer.
            SyntaxTerm::Subtract(left, right) => self
                .contract_pointer_element_type(left, typing)
                .filter(|_| self.contract_pointer_element_type(right, typing).is_none()),
            // A call's pointer result steps by the pointee of its recorded
            // type, as `contract_expression_click_type` reads its slice.
            SyntaxTerm::RegionResult(region) => self
                .retained_states?
                .region_result_value_at(region, typing.call_result_point())
                .ok()?
                .value()
                .pointer()?
                .program_type()
                .pointee_type(),
            SyntaxTerm::RegionAllocation(region) => self
                .retained_states?
                .region_allocation(region)
                .ok()?
                .program_type()
                .pointee_type(),
            // A row of a multidimensional array, written with fewer
            // subscripts than it has dimensions, steps by the array's
            // element; a complete element read as a pointer, by its pointee.
            SyntaxTerm::ArrayIndex {
                array_type,
                indexes,
                ..
            } => {
                let element = array_type.indexed_leaf_type()?;
                if indexes.len() < array_type.index_strides()?.len() {
                    Some(element)
                } else {
                    element.pointee_type()
                }
            }
            // `base[i]` read as a pointer, as `at(P, out[0])` is: the
            // pointee of the pointer element `base` steps by.
            SyntaxTerm::Index(base, _) => self
                .contract_pointer_element_type(base, typing)?
                .pointee_type(),
            SyntaxTerm::MethodCall {
                receiver,
                method,
                arguments,
            } if method == "as_ptr" && arguments.is_empty() => {
                if let Some(ClickType::Program(element)) =
                    self.contract_expression_click_type(receiver, typing)
                    && let Some(pointee) = element.to_kernel_type().slice_element()
                    && !matches!(pointee, ProgramType::Parameter(_))
                {
                    return Some(pointee);
                }
                let slice = contract_expression_as_program_expression(receiver)?;
                match self.declarations.slice_expression_type(&slice, typing)? {
                    element @ ProgramType::Pointer(
                        interned!(ProgramType::Slice(_) | ProgramType::Str),
                    ) => element
                        .slice_element()
                        .filter(|pointee| !matches!(pointee, ProgramType::Parameter(_))),
                    _ => None,
                }
            }
            SyntaxTerm::Call { name, arguments } => {
                match (
                    super::generic_instance_source_name(name),
                    arguments.as_slice(),
                ) {
                    (crate::surface::RUST_STR_AS_PTR, [_]) => Some(ProgramType::UInt8),
                    (crate::surface::RUST_SLICE_AS_PTR, [slice]) => {
                        if let Some(ClickType::Program(element)) =
                            self.contract_expression_click_type(slice, typing)
                            && let Some(pointee) = element.to_kernel_type().slice_element()
                            && !matches!(pointee, ProgramType::Parameter(_))
                        {
                            return Some(pointee);
                        }
                        let slice = contract_expression_as_program_expression(slice)?;
                        match self.declarations.slice_expression_type(&slice, typing)? {
                            element @ ProgramType::Pointer(
                                interned!(ProgramType::Slice(_) | ProgramType::Str),
                            ) => element
                                .slice_element()
                                .filter(|pointee| !matches!(pointee, ProgramType::Parameter(_))),
                            _ => None,
                        }
                    }
                    _ => {
                        let definition = self.definitions.functions.get(name)?;
                        self.instantiate_click_function_for_call(definition, arguments, typing)
                            .ok()?
                            .return_type()
                            .interface_type()?
                            .subscript_type()
                            .map(InterfaceType::to_kernel_type)
                    }
                }
            }
            _ => None,
        }
    }

    /// The element type a contract expression steps by when it is a pointer:
    /// an array reference or a pointer-valued binding in scope, a pointer
    /// fragment, or pointer arithmetic on one. `None` for a scalar.
    /// Whether a contract cast's operand is a `void *`, by its Surface type or,
    /// for a C name, by its declared type.
    pub(super) fn contract_operand_is_void_pointer(
        &self,
        operand: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        if matches!(
            self.contract_expression_click_type(operand, typing),
            Some(ClickType::Program(InterfaceType::Pointer(interned!(
                InterfaceType::Void
            ))))
        ) {
            return true;
        }
        match operand {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
                self.declarations
                    .c_variable_type(name.clone(), typing.read_point())
                    == Some(ProgramType::Void.ptr())
            }
            // A name bound to a `void *` value, whatever object it may name.
            SyntaxTerm::ProgramBinding(name) => {
                typing
                    .program_binding_click_type(name)
                    .and_then(|click_type| click_type.interface_type())
                    == Some(InterfaceType::Void.ptr())
            }
            SyntaxTerm::Old(expression)
            | SyntaxTerm::Exact(expression)
            | SyntaxTerm::At { expression, .. } => {
                self.contract_operand_is_void_pointer(expression, typing)
            }
            // A `void *` stepped by bytes is a `void *`.
            SyntaxTerm::Add(pointer, _) => self.contract_operand_is_void_pointer(pointer, typing),
            _ => false,
        }
    }
    /// The spelling of `operand`'s type when it is a pointer that states no
    /// pointee type ([`pointee_less_pointer_spelling`]): a cast to one, a
    /// `load` of one, a byte offset of one, or a binding, parameter or call
    /// of that type.
    pub(super) fn pointee_less_operand(
        &self,
        operand: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<&'static str> {
        let spelling = match operand {
            SyntaxTerm::CUnary { operand, op } => match op {
                CUnaryOp::Cast(shape) => pointee_less_pointer_spelling(shape.target_type),
                CUnaryOp::TypedLoad(shape) => pointee_less_pointer_spelling(shape.value_type),
                CUnaryOp::PointerOffsetBytes(_) => {
                    contract_expression_as_program_expression(operand)
                        .and_then(|pointer| self.pointee_less_program_operand(&pointer, typing))
                        .or_else(|| self.pointee_less_operand(operand, typing))
                }
                _ => None,
            },
            SyntaxTerm::ProgramExpression(lowered) => {
                self.pointee_less_program_operand(lowered, typing)
            }
            SyntaxTerm::MemoryLoad { value_type, .. } => pointee_less_pointer_spelling(*value_type),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.pointee_less_operand(inner, typing),
            // A call's recorded `void *` result.
            SyntaxTerm::RegionResult(region) => {
                match self.retained_states.and_then(|states| {
                    states
                        .region_result_value_at(region, typing.call_result_point())
                        .ok()
                }) {
                    Some(value) => {
                        pointee_less_pointer_spelling(value.value().pointer()?.program_type())
                    }
                    None => None,
                }
            }
            _ => match self.contract_expression_click_type(operand, typing) {
                Some(ClickType::Program(operand_type)) => {
                    pointee_less_pointer_spelling(operand_type.to_kernel_type())
                }
                _ => None,
            },
        };
        spelling.or_else(|| {
            self.contract_operand_is_void_pointer(operand, typing)
                .then_some("void *")
        })
    }
    /// [`Self::pointee_less_operand`] for a lowered C fragment.
    pub(super) fn pointee_less_program_operand(
        &self,
        operand: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<&'static str> {
        match operand {
            ProgramExpression::Cast { target_type, .. } => {
                pointee_less_pointer_spelling(*target_type)
            }
            ProgramExpression::TypedLoad { value_type, .. } => {
                pointee_less_pointer_spelling(*value_type)
            }
            ProgramExpression::Value(literal_value)
                if let Some(pointer) = literal_value.value().pointer() =>
            {
                pointee_less_pointer_spelling(pointer.program_type())
            }
            ProgramExpression::PointerOffsetBytes { pointer, .. } => {
                self.pointee_less_program_operand(pointer, typing)
            }
            ProgramExpression::Add(left, right) => self
                .pointee_less_program_operand(left, typing)
                .or_else(|| self.pointee_less_program_operand(right, typing)),
            ProgramExpression::Subtract(left, right) => self
                .pointee_less_program_operand(left, typing)
                .filter(|_| self.pointee_less_program_operand(right, typing).is_none()),
            ProgramExpression::Variable(name @ crate::kernel::BindingName::Named(_)) => match self
                .contract_expression_click_type(
                    &SyntaxTerm::ProgramExpression(operand.clone()),
                    typing,
                ) {
                Some(ClickType::Program(operand_type)) => {
                    pointee_less_pointer_spelling(operand_type.to_kernel_type())
                }
                _ => None,
            }
            .or_else(|| {
                self.declarations
                    .c_variable_type(name.clone(), typing.read_point())
                    .and_then(pointee_less_pointer_spelling)
            }),
            _ => None,
        }
    }
    /// Refuses `*q` and `q[i]` when `q` is a `Pointer` or a `void *`, and
    /// `q + k` and `q - k` when `q` is a `Pointer`: it has no pointee type to
    /// read at or step by. A `void *` steps by one byte, as in C.
    /// The type `*expression` reads at, and the element `expression[i]`
    /// steps by: a `let`'s stated pointee or its value's, a call result's
    /// recorded pointee, a cast's target pointee, a name's bound array or
    /// pointer, the contract result's pointee, a declared pointer or a
    /// global's element or pointee, or a resolved C expression's. `None`
    /// where none of these is known.
    pub(super) fn pointee_element_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        // A generated binder, such as one a defining equation binds an
        // argument to, steps by its declared type's pointee.
        if let Some(binder) = expression.generated_binder()
            && let Some(pointee) = typing
                .binding_click_type(&crate::surface::binders::SurfaceBinder::Generated(binder))
                .as_ref()
                .and_then(ClickType::interface_type)
                .and_then(|ty| ty.to_kernel_type().pointee_type())
        {
            return Some(pointee);
        }
        match expression {
            SyntaxTerm::Let {
                value,
                body,
                name,
                click_type,
            } if contract_expression_names_binder(body, name) => click_type
                .as_ref()
                .and_then(ClickType::interface_type)
                .and_then(|ty| ty.to_kernel_type().pointee_type())
                .or_else(|| self.pointee_element_type(value, typing))
                // A value such as a pure call's pointer result steps by the
                // pointee of the type it elaborates at.
                .or_else(|| {
                    self.contract_expression_click_type(value, typing)
                        .as_ref()
                        .and_then(ClickType::interface_type)
                        .and_then(|ty| ty.to_kernel_type().pointee_type())
                }),
            // A call's result steps by its recorded pointer's pointee:
            // `statement(0).call(make, 0).result[1]` for a `uint8 *` result
            // reads the byte at offset 1.
            SyntaxTerm::RegionResult(region) => {
                match self
                    .retained_states?
                    .region_result_value_at(region, typing.call_result_point())
                    .ok()?
                    .value()
                    .pointer()
                {
                    Some(pointer) => pointer.program_type().pointee_type(),
                    None => None,
                }
            }
            // An allocation steps by the pointee of the pointer its call
            // recorded, as comparison elaboration types it.
            SyntaxTerm::RegionAllocation(region) => self
                .retained_states?
                .region_allocation(region)
                .ok()?
                .program_type()
                .pointee_type(),
            SyntaxTerm::ProgramBinding(name) => self.named_pointee_element_type(name, typing),
            SyntaxTerm::AlgebraicMatch { .. } => self.matched_pointee(expression, typing),
            SyntaxTerm::MemoryLoad { value_type, .. } => value_type.subscript_type(),
            SyntaxTerm::Call { .. } => self
                .contract_expression_click_type(expression, typing)?
                .interface_type()?
                .to_kernel_type()
                .pointee_type(),
            SyntaxTerm::CUnary { operand, op } => match op {
                CUnaryOp::Cast(shape) => shape.target_type.pointee_type(),
                CUnaryOp::Load => self.pointee_element_type(operand, typing)?.pointee_type(),
                CUnaryOp::PointerOffsetBytes(_) => self.pointee_element_type(operand, typing),
                CUnaryOp::TypedLoad(shape) => shape.value_type.subscript_type(),
                _ => contract_expression_as_program_expression(expression).and_then(|lowered| {
                    self.declarations
                        .program_expression_array_element_type(&lowered, typing)
                }),
            },
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => typing
                .bound_array_element_type(name)
                .or_else(|| self.name_pointee_element_type(name, typing)),
            // A held resource's arguments are substituted as C values. A
            // pointer value carries its own pointee type, which is the
            // element an index steps by; `uint8*` must not read as `int32*`.
            SyntaxTerm::ProgramExpression(lowered)
            | SyntaxTerm::QualifiedC { lowered, .. }
            | SyntaxTerm::Field { lowered, .. } => self
                .declarations
                .program_expression_array_element_type(lowered, typing),
            SyntaxTerm::At { expression, .. }
            | SyntaxTerm::Old(expression)
            | SyntaxTerm::Exact(expression) => self.pointee_element_type(expression, typing),
            SyntaxTerm::Add(left, right) => self
                .pointee_element_type(left, typing)
                .or_else(|| self.pointee_element_type(right, typing)),
            SyntaxTerm::Subtract(left, right) => self
                .pointee_element_type(left, typing)
                .filter(|_| self.pointee_element_type(right, typing).is_none()),
            // `pp[0]` for an `int32 **` `pp` is an `int32 *`, which steps by
            // `int32`.
            SyntaxTerm::Index(base, _) => self.pointee_element_type(base, typing)?.pointee_type(),
            _ => None,
        }
    }

    /// The pointee or element of the name `name`: within a contract, the
    /// result's pointee; any other name's as `named_pointee_element_type`
    /// finds it.
    pub(super) fn name_pointee_element_type(
        &self,
        name: &str,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        if name == "result" && typing.contract_result_in_scope() {
            return self
                .declarations
                .result_type
                .pointee_type()
                .or_else(|| typing.contract_result_pointee_type());
        }
        self.named_pointee_element_type(name, typing)
    }

    /// The pointee or element of the C name `name`: its declared pointer's,
    /// a global array's element, a global pointer's pointee, or the pointee
    /// of the pointer it is bound to.
    fn named_pointee_element_type(
        &self,
        name: &str,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        let binding = crate::kernel::BindingName::from(name.to_string());
        self.declarations
            .declared_pointer_element_type(name.to_string(), typing.read_point())
            .or_else(|| self.declarations.global_array_element_type(&binding))
            // A global pointer, such as `uint8 *current`, steps by its
            // declared pointee.
            .or_else(|| {
                self.declarations
                    .global_object_type(&binding)
                    .and_then(ProgramType::pointee_type)
            })
            .or_else(|| typing.bound_pointer_pointee_type(name))
    }

    pub(super) fn refuse_untyped_pointer_access(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<(), String> {
        let refused_program = |lowered: &ProgramExpression| match lowered {
            ProgramExpression::Load(pointer) | ProgramExpression::Index(pointer, _) => {
                self.pointee_less_program_operand(pointer, typing)
            }
            ProgramExpression::Add(left, right) | ProgramExpression::Subtract(left, right) => {
                pointee_less_step_refusal(
                    self.pointee_less_program_operand(left, typing),
                    self.pointee_less_program_operand(right, typing),
                    matches!(lowered, ProgramExpression::Subtract(..)),
                )
            }
            _ => None,
        };
        let refused = match expression {
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::Load,
            } => contract_expression_as_program_expression(operand)
                .and_then(|pointer| self.pointee_less_program_operand(&pointer, typing))
                .or_else(|| self.pointee_less_operand(operand, typing)),
            SyntaxTerm::CUnary { .. } => None,
            SyntaxTerm::ProgramExpression(lowered) => refused_program(lowered),
            SyntaxTerm::ArrayIndex { base, lowered, .. } => {
                refused_program(lowered).or_else(|| self.pointee_less_operand(base, typing))
            }
            SyntaxTerm::Index(base, _) => self.pointee_less_operand(base, typing),
            SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) => {
                pointee_less_step_refusal(
                    self.pointee_less_operand(left, typing),
                    self.pointee_less_operand(right, typing),
                    matches!(expression, SyntaxTerm::Subtract(..)),
                )
            }
            _ => None,
        };
        match refused {
            Some(spelling) => Err(pointee_less_access_message(spelling)),
            None => Ok(()),
        }
    }

    /// A saved range uses the layout of the value the pointer names.
    /// The stride survives binding or projecting a result. Observing the
    /// range does not permit arithmetic on a Rust reference.
    pub(super) fn saved_memory_element_width(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<u32>, String> {
        if let SyntaxTerm::At {
            selector,
            expression,
        } = base
        {
            return self.saved_memory_element_width(expression, &typing.at_call(selector));
        }
        if let Some(ProgramType::Parameter(name)) = self.contract_pointer_element_type(base, typing)
            && !name.has_abstract_size()
            && name.cell_width() != 0
        {
            return Ok(Some(name.cell_width()));
        }
        self.contract_pointer_element_width(base, typing)
    }

    /// Physical element widths take precedence over scalar resource carriers.
    pub(super) fn contract_pointer_element_width(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<u32>, String> {
        if let Some(ty) = self.arithmetic_name_type(expression, typing) {
            return self
                .definitions
                .element_width_if_pointer(ty.to_kernel_type().subscript_type());
        }
        match expression {
            SyntaxTerm::RegionResult(region) => {
                let Some(pointer) = self.retained_states.and_then(|states| {
                    let value = states
                        .region_result_value_at(region, typing.call_result_point())
                        .ok()?;
                    value.value().pointer().cloned()
                }) else {
                    return Ok(None);
                };
                self.definitions.pointer_element_width(&pointer).map(Some)
            }
            SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => self
                .program_expression_array_element_width(
                    &ProgramExpression::Variable(name.clone().into()),
                    typing,
                ),
            SyntaxTerm::QualifiedC { lowered, .. }
            | SyntaxTerm::ProgramExpression(lowered)
            | SyntaxTerm::Field { lowered, .. } => {
                self.program_expression_array_element_width(lowered, typing)
            }
            SyntaxTerm::CUnary { operand, op } => {
                match contract_expression_as_program_expression(expression) {
                    Some(lowered) => self.program_expression_array_element_width(&lowered, typing),
                    // An operand with no C form, such as a pure value: the
                    // operation's own type answers, or the operand's pointer
                    // that `byte_offset` moves.
                    None => match op {
                        CUnaryOp::Cast(shape) => self
                            .definitions
                            .element_width_if_pointer(shape.target_type.pointee_type()),
                        CUnaryOp::TypedLoad(shape) => self
                            .definitions
                            .element_width_if_pointer(shape.value_type.subscript_type()),
                        CUnaryOp::PointerOffsetBytes(_) => {
                            self.contract_pointer_element_width(operand, typing)
                        }
                        _ => Ok(None),
                    },
                }
            }
            SyntaxTerm::Old(inner) | SyntaxTerm::Exact(inner) => {
                self.contract_pointer_element_width(inner, typing)
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => self.contract_pointer_element_width(expression, &typing.at_call(selector)),
            SyntaxTerm::Add(left, right) => {
                match self.contract_pointer_element_width(left, typing)? {
                    Some(width) => Ok(Some(width)),
                    None => self.contract_pointer_element_width(right, typing),
                }
            }
            SyntaxTerm::Subtract(left, right) => {
                if self
                    .contract_pointer_element_width(right, typing)?
                    .is_some()
                {
                    return Ok(None);
                }
                self.contract_pointer_element_width(left, typing)
            }
            _ => self
                .definitions
                .element_width_if_pointer(self.contract_pointer_element_type(expression, typing)),
        }
    }

    /// Derive the stride from the same pointee used for loads. A nominal
    /// record needs its source layout, including through a cast or a field.
    pub(super) fn program_expression_array_element_width(
        &self,
        expression: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<u32>, String> {
        self.definitions
            .element_width_if_pointer(self.program_expression_pointer_element(expression, typing))
    }

    /// Address conversions need the declared pointer type even for an
    /// incomplete or abstract pointee. Only a step needs its physical size.
    pub(super) fn program_expression_pointer_element(
        &self,
        expression: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        if let Some(ty) = self.direct_pointer_type(expression, typing) {
            return ty.pointee_type();
        }
        if let ProgramExpression::Subtract(_, right) = expression
            && self
                .program_expression_array_element_type(right, typing)
                .is_some()
        {
            return None;
        }
        self.program_expression_array_element_type(expression, typing)
    }

    /// A literal pointer carries its type. A C name has the type of
    /// its declaration even when the pointer came from a cast.
    fn direct_pointer_type(
        &self,
        expression: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        match expression {
            ProgramExpression::Value(literal_value)
                if let Some(pointer) = literal_value.value().pointer() =>
            {
                Some(pointer.program_type())
            }
            ProgramExpression::Variable(name) => typing.bound_pointer_type(name),
            _ => None,
        }
    }

    /// Whether `expression` calls a generic function whose result type, a
    /// type parameter, is algebraic at this call: `vec::get(v, i)` with `v`
    /// a `Vec<T>` of a theorem's rigid `T`.
    pub(super) fn generic_call_returns_algebraic(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        // Select the comparison using the instantiated result even under
        // old/at. Inference needs the scope of the named program point,
        // but only for a call whose result depends on its arguments.
        let mut call = expression;
        while let SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } = call
        {
            call = inner;
        }
        let SyntaxTerm::Call { name, arguments } = call else {
            return false;
        };
        let Some(definition) = self.definitions.functions.get(name) else {
            return false;
        };
        if !matches!(definition.return_type(), ClickType::Parameter(_)) {
            return false;
        }
        if !matches!(expression, SyntaxTerm::Call { .. }) {
            return matches!(
                self.algebraic_argument_click_type(expression, typing),
                Ok(Some(ClickType::Algebraic(_)))
            );
        }
        self.call_result_type(definition, arguments, typing)
            .is_ok_and(|ty| matches!(ty, ClickType::Algebraic(_)))
    }

    pub(super) fn instantiate_click_function_for_call(
        &self,
        definition: &ClickFunctionDefinition,
        arguments: &CallArguments,
        typing: &TypingEnvironment<'_>,
    ) -> Result<ClickFunctionDefinition, String> {
        if definition.type_parameters().is_empty() {
            return Ok(definition.clone());
        }
        let substitution = self.function_substitution(definition, arguments, typing)?;
        bounds::select_function(self.definitions.functions, definition, &substitution)
    }

    /// A result T can be Integer. Compute the header only, without
    /// copying or specializing the body for a static query.
    fn call_result_type(
        &self,
        definition: &ClickFunctionDefinition,
        arguments: &CallArguments,
        typing: &TypingEnvironment<'_>,
    ) -> Result<ClickType, String> {
        if definition.type_parameters().is_empty() {
            return Ok(definition.return_type().clone());
        }
        let substitution = self.function_substitution(definition, arguments, typing)?;
        generics::instantiate_click_type(definition.return_type(), &substitution)
    }

    pub(super) fn function_substitution(
        &self,
        definition: &ClickFunctionDefinition,
        arguments: &CallArguments,
        typing: &TypingEnvironment<'_>,
    ) -> Result<generics::TypeSubstitution, String> {
        let substitution = self.infer_call_substitution(
            "function",
            definition.name(),
            definition.type_parameters(),
            definition.parameters(),
            arguments,
            typing,
        )?;
        self.definitions
            .check_type_arguments(&definition.type_bounds, &substitution)?;
        Ok(substitution)
    }

    /// Why a call to `definition` does not meet its type bounds, where this
    /// context can type the arguments.
    pub(super) fn unmet_function_bound(
        &self,
        definition: &ClickFunctionDefinition,
        arguments: &CallArguments,
        typing: &TypingEnvironment<'_>,
    ) -> Option<String> {
        if definition.type_bounds.is_empty() {
            return None;
        }
        let substitution = self
            .infer_call_substitution(
                "function",
                definition.name(),
                definition.type_parameters(),
                definition.parameters(),
                arguments,
                typing,
            )
            .ok()?;
        self.definitions
            .check_type_arguments(&definition.type_bounds, &substitution)
            .err()
    }

    /// `definition` instantiated for its arguments, as a generic function
    /// is ([`Self::instantiate_click_function_for_call`]). `None` where this
    /// context cannot type the arguments, and an error where it types them
    /// and a type argument does not meet its bound.
    pub(super) fn instantiate_predicate_for_call(
        &self,
        definition: &PredicateDefinition,
        arguments: &CallArguments,
        typing: &TypingEnvironment<'_>,
    ) -> Option<Result<PredicateDefinition, String>> {
        if definition.type_parameters().is_empty() {
            return Some(Ok(definition.clone()));
        }
        let substitution = self
            .infer_call_substitution(
                "predicate",
                definition.name(),
                definition.type_parameters(),
                definition.parameters(),
                arguments,
                typing,
            )
            .ok()?;
        Some(
            self.definitions
                .check_type_arguments(&definition.type_bounds, &substitution)
                .and_then(|()| {
                    bounds::select_predicate(self.definitions, definition, &substitution)
                }),
        )
    }

    fn infer_call_substitution(
        &self,
        kind: &str,
        name: &str,
        type_parameters: &[String],
        parameters: &[FunctionParameter],
        arguments: &CallArguments,
        typing: &TypingEnvironment<'_>,
    ) -> Result<generics::TypeSubstitution, String> {
        let argument_types = parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| {
                self.infer_call_argument_type(parameter.click_type(), argument, typing)
            })
            .collect::<Result<Vec<_>, _>>()?;
        generics::infer_type_substitution(
            kind,
            name,
            type_parameters,
            parameters.iter().map(|parameter| parameter.click_type()),
            arguments,
            argument_types,
        )
        .inspect_err(|message| self.record_type_inference_failure(message))
    }

    pub(super) fn infer_call_argument_type(
        &self,
        expected: &ClickType,
        argument: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        match expected {
            ClickType::Resource => Ok(Some(ClickType::Resource)),
            ClickType::Function { .. } => self
                .contract_expression_click_type(argument, typing)
                .map(Some)
                .ok_or_else(|| "callback argument needs a concrete lambda".into()),
            ClickType::Proposition => Err("proposition parameters are not supported yet".into()),
            // The argument's type by the rules lowering it would apply, without
            // lowering it.
            ClickType::Algebraic(_) => self.algebraic_argument_click_type(argument, typing),
            // A `T*` parameter binds `T` from the argument's pointer type,
            // as a `T` parameter binds it from the argument's type.
            ClickType::Program(ty) if ty.element_parameter().is_some() => {
                self.infer_value_type(argument, typing)
            }
            ClickType::Parameter(_) => integer_inference::infer(
                argument,
                integer_inference::Context::Argument(expected),
                &|term| self.infer_value_type(term, typing),
            ),
            ClickType::Program(_) => Ok(Some(expected.clone())),
            ClickType::Integer => Ok(Some(ClickType::Integer)),
        }
    }

    /// The type of an argument passed where an algebraic value is expected,
    /// by the rules lowering such an argument applies, without lowering it:
    /// a program value of an enum or library type is that type's algebraic
    /// value; `old(..)` and `at(..)` type their operand in the scope of the
    /// point they name; a bare name is an algebraic binding or an error; a
    /// call is its instance's result; anything else has its synthesized type.
    /// Over the gate this answered exactly as lowering the argument did,
    /// errors included.
    pub(super) fn algebraic_argument_click_type(
        &self,
        argument: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        if let Some(enum_type) = self.enum_program_value_type(argument, typing) {
            return Ok(Some(generics::click_type_from_algebraic_value_type(
                &enum_type.algebraic_type().value_type(),
            )));
        }
        match argument {
            // The operand is typed where it is read: a local named in it is
            // one in scope at that point, as lowering reads it there.
            SyntaxTerm::Old(inner) => {
                let entry = typing.at_entry(&self.point_inputs())?;
                self.algebraic_argument_click_type(inner, &typing.over(&*entry))
            }
            SyntaxTerm::At {
                selector:
                    selector @ ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }),
                expression: inner,
            } => {
                let entry = typing.at_entry(&self.point_inputs())?;
                let typing = typing.at_call(selector);
                self.algebraic_argument_click_type(inner, &typing.over(&*entry))
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let retained_state =
                    typing.at_point(selector, &self.point_inputs())?.ok_or_else(|| {
                        "algebraic values at unresolved program points are not supported in this slice"
                            .to_string()
                    })?;
                self.algebraic_argument_click_type(expression, &typing.over(&*retained_state))
            }
            // A bare name is an algebraic binding or nothing: an Integer or
            // program binding of that name does not make it algebraic.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => typing
                .algebraic_binding_click_type(name)
                .map(Some)
                .ok_or_else(|| format!("`{name}` is not an algebraic binding in this scope")),
            SyntaxTerm::Call { name, arguments } if name != "to_nat" => {
                let Some(definition) = self.definitions.functions.get(name) else {
                    return Ok(None);
                };
                self.call_result_type(definition, arguments, typing)
                    .map(Some)
            }
            _ => Ok(self.contract_expression_click_type(argument, typing)),
        }
    }

    pub(super) fn infer_leaf_type(
        &self,
        argument: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        if let Some(cast_type) = generics::explicit_cast_click_type(argument) {
            return Ok(Some(cast_type));
        }
        // A generated binder, such as a `let` a defining equation binds an
        // argument to, has the type its binding declares.
        if let Some(binder) = argument.generated_binder()
            && let Some(click_type) = typing
                .binding_click_type(&crate::surface::binders::SurfaceBinder::Generated(binder))
        {
            return Ok(Some(click_type));
        }
        match argument {
            SyntaxTerm::Old(inner) | SyntaxTerm::Exact(inner) => {
                self.infer_value_type(inner, typing)
            }
            SyntaxTerm::At {
                selector,
                expression: inner,
            } => {
                if let Ok(Some(scope)) = typing.at_point(selector, &self.point_inputs())
                    && let Some(found) = self.infer_value_type(inner, &typing.over(&*scope))?
                {
                    return Ok(Some(found));
                }
                self.infer_value_type(inner, typing)
            }
            SyntaxTerm::ResourceField(access) => Ok(access.click_type.clone()),
            SyntaxTerm::Field {
                field_type: Some(field_type),
                ..
            } => Ok(Some(ClickType::Program(*field_type))),
            SyntaxTerm::Field {
                field_type: None,
                lowered,
                ..
            } => {
                if let ProgramExpression::TypedLoad { value_type, .. } = lowered {
                    return Ok(Some(ClickType::Program(InterfaceType::from(*value_type))));
                }
                if let Some(slice) = self.declarations.slice_expression_type(lowered, typing) {
                    return Ok(Some(ClickType::Program(InterfaceType::from(slice))));
                }
                if let Some(value_type) = self.copied_parameter_read_type(argument) {
                    return Ok(Some(ClickType::Program(InterfaceType::from(value_type))));
                }
                Ok(None)
            }
            // A typed load, `load<int32>(p)`, has the type it states.
            SyntaxTerm::MemoryLoad { value_type, .. }
            | SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad { value_type, .. }) => {
                Ok(Some(ClickType::Program(InterfaceType::from(*value_type))))
            }
            SyntaxTerm::CUnary {
                op: CUnaryOp::TypedLoad(shape),
                ..
            } => Ok(Some(ClickType::Program(InterfaceType::from(
                shape.value_type,
            )))),
            SyntaxTerm::Package { form, .. } => Ok(Some(ClickType::Algebraic(form.result()))),
            SyntaxTerm::TypeValue(_) | SyntaxTerm::TypeOf(_) => Ok(Some(ClickType::type_value())),
            SyntaxTerm::AlgebraicVariable { algebraic_type, .. }
            | SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
                Ok(Some(ClickType::Algebraic(algebraic_type.clone())))
            }
            // A binder whose value states no type, such as a match arm's
            // slice binder, has the type its binding gives it.
            SyntaxTerm::Binding(name) => Ok(typing
                .algebraic_binding_click_type(name)
                .or_else(|| typing.program_binding_click_type(name))
                .or_else(|| self.contract_expression_click_type(argument, typing))),
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => Ok(Some(
                generics::click_type_from_stored_value(value.retained()),
            )),
            // A Rust slice named as the program resolves it, `program::s`,
            // has its declared slice type.
            SyntaxTerm::ProgramBinding(name)
                if let Some(slice) = self
                    .declarations
                    .local_type_state
                    .and_then(|state| {
                        let id = state.locals().visible_local_declaration(name)?;
                        state.local_object_type(crate::kernel::BindingName::Local(id.clone()))
                    })
                    .filter(|ty| ty.is_slice_pointer())
                    .or_else(|| {
                        self.declarations.slice_expression_type(
                            &ProgramExpression::Variable(name.as_str().into()),
                            typing,
                        )
                    }) =>
            {
                Ok(Some(ClickType::Program(InterfaceType::from(slice))))
            }
            SyntaxTerm::ProgramBinding(name) => Ok(self.qualified_program_type(name, typing)),
            // A Rust slice's components, `s.len()` and `s.as_ptr()`, and a
            // slice a Rust call returned (step 3c-i).
            SyntaxTerm::ProgramExpression(
                ProgramExpression::SliceLength(_) | ProgramExpression::SliceData(_),
            )
            | SyntaxTerm::RegionResult(_) => {
                Ok(self.contract_expression_click_type(argument, typing))
            }
            // A program variable, such as a slice parameter passed to a pure
            // function, has its declared type.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => Ok(self
                .contract_result_type(name, typing)
                .or_else(|| typing.algebraic_binding_click_type(name))
                .or_else(|| typing.program_binding_click_type(name))
                .or_else(|| self.contract_expression_click_type(argument, typing))
                .or_else(|| {
                    // A Rust slice parameter or local's type is its declared
                    // slice type (`design/rust-slice-values.md`, step 3b).
                    let slice = self
                        .declarations
                        .slice_expression_type(
                            &ProgramExpression::Variable(crate::kernel::BindingName::Named(
                                name.clone(),
                            )),
                            typing,
                        )
                        .or_else(|| {
                            let slice @ ProgramType::Pointer(
                                interned!(ProgramType::Slice(_) | ProgramType::Str),
                            ) = self
                                .declarations
                                .c_variable_type(name.as_str(), typing.read_point())?
                            else {
                                return None;
                            };
                            Some(slice)
                        })?;
                    Some(ClickType::Program(InterfaceType::from(slice)))
                })),
            // A local or parameter raised by its declaration, rather than
            // spelled by name, has the type its source spelling has: where
            // that spelling is unique it resolves back to this declaration.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Local(id),
            )) => {
                if let Some(slice) = self.declarations.slice_expression_type(
                    &ProgramExpression::Variable(crate::kernel::BindingName::Local(id.clone())),
                    typing,
                ) {
                    return Ok(Some(ClickType::Program(InterfaceType::from(slice))));
                }
                match id.source_spelling() {
                    Some(spelling) => self.infer_value_type(
                        &SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::BindingName::Named(spelling.into()),
                        )),
                        typing,
                    ),
                    None => Ok(None),
                }
            }
            // `with_address(p, word)` has `p`'s type.
            SyntaxTerm::Call { name, arguments }
                if name == crate::surface::WITH_ADDRESS && arguments.len() == 2 =>
            {
                self.infer_value_type(&arguments[0], typing)
            }
            SyntaxTerm::Call { name, arguments } => {
                let definition = self
                    .definitions
                    .functions
                    .get(name)
                    .ok_or_else(|| format!("unknown function `{name}`"))?;
                self.call_result_type(definition, arguments, typing)
                    .map(Some)
            }
            // An element's address, `&bytes[1]`, is a pointer to the element.
            SyntaxTerm::ProgramExpression(
                ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(_, _),
            )
            | SyntaxTerm::CUnary {
                op: CUnaryOp::AddressOf { .. } | CUnaryOp::CheckedObjectAddress(_),
                ..
            } => Ok(self
                .contract_expression_click_type(argument, typing)
                .or_else(|| self.element_pointer_click_type(argument, typing))),
            _ => Ok(None),
        }
    }

    /// The pointer to the scalar element `pointer` declares, as a Click type.
    fn element_pointer_click_type(
        &self,
        pointer: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickType> {
        self.contract_pointer_element_type(pointer, typing)
            .filter(|element| !element.is_thin_pointer())
            .map(|element| InterfaceType::from(element).ptr())
            .map(ClickType::Program)
    }

    /// The element width a pure call's result steps by when the call
    /// returns a pointer: its declared result's pointee, at the call's own
    /// type arguments. `None` for any other expression or result.
    pub(super) fn call_pointer_element_width(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<u32>, String> {
        // A state changes the value read, not the call's declared type.
        if let SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } = expression
        {
            return self.call_pointer_element_width(inner, typing);
        }
        // Only a declared pure function with a pointer result: a built-in
        // conversion such as `to_int32` is not one.
        let SyntaxTerm::Call { name, .. } = expression else {
            return Ok(None);
        };
        if !self
            .definitions
            .functions
            .get(name)
            .is_some_and(|definition| match definition.return_type() {
                ClickType::Program(interface_type) => {
                    interface_type.is_thin_pointer()
                        || matches!(
                            interface_type,
                            InterfaceType::Pointer(interned!(InterfaceType::Parameter(_)))
                        )
                }
                _ => false,
            })
        {
            return Ok(None);
        }
        self.definitions.element_width_if_pointer(
            self.infer_value_type(expression, typing)?
                .and_then(|result| result.interface_type())
                .and_then(InterfaceType::subscript_type)
                .map(InterfaceType::to_kernel_type),
        )
    }

    /// Whether a range's endpoints make a fold's item a `uint64`: one
    /// endpoint is a `uint64`.
    pub(super) fn range_bounds_are_uint64(
        &self,
        start: &SyntaxTerm,
        end: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        [start, end].into_iter().any(|bound| {
            matches!(
                self.range_bound_type(bound, typing),
                Some(InterfaceType::UInt64(_))
            )
        })
    }

    /// The type of a range's endpoint, by C's promotions and conversions.
    /// `None` where it has no static type here.
    fn range_bound_type(
        &self,
        bound: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<InterfaceType> {
        if let Ok(Some(ClickType::Program(ty))) = self.infer_value_type(bound, typing) {
            return Some(ty);
        }
        let bound_type = self.contract_expression_click_type(bound, typing);
        // The lowering context may not type `n + 1u64`, though it falls
        // back to the C declaration of `n` below.
        if bound_type.is_none()
            && let SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) = bound
        {
            let [left, right] = [left, right].map(|side| self.range_bound_type(side, typing));
            return left
                .or(right)
                .map(|_| integer_inference::range_item_type(left, right));
        }
        // A written cast, `n as uint64`, has the type it names.
        if let Some(cast) = generics::explicit_cast_click_type(bound) {
            return cast.interface_type();
        }
        bound_type.and_then(|ty| ty.interface_type()).or_else(|| {
            match bound {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
                    self.declarations.c_variable_type(name, typing.read_point())
                }
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                    Some(value.program_type())
                }
                _ => None,
            }
            .map(InterfaceType::from)
        })
    }

    /// Elaborate a whole clause: its connectives and each construct under
    /// them, a binder form's body where the binder has its declared type,
    /// or a range item the type its endpoints give it.
    pub(super) fn elaborate_clause(
        &self,
        proposition: &SyntaxProposition,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceProposition {
        #[cfg(test)]
        CLAUSE_ELABORATIONS.set(CLAUSE_ELABORATIONS.get() + 1);
        self.elaborate_proposition(proposition, typing)
    }

    /// The Surface form of a binder form, with its body elaborated by
    /// `elaborate_clause` where the binder is in scope; `None` for any
    /// other construct.
    pub(super) fn elaborate_binder(
        &self,
        syntax: &SyntaxProposition,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
        use crate::surface::typed_surface::Quantifier;
        let quantified = |quantifier,
                          name: &SurfaceBinder,
                          display_name: crate::kernel::BindingName,
                          click_type: &ClickType,
                          body| {
            SurfaceProposition::Quantified {
                quantifier,
                name: name.clone(),
                display_name,
                click_type: click_type.clone(),
                body: Box::new(
                    self.elaborate_clause(body, &typing.with_declared(name, click_type.clone())),
                ),
            }
        };
        let range = |quantifier, start, end, item: &SurfaceBinder, body| {
            let bounds = [start, end].map(|bound| self.range_bound_type(bound, typing));
            // An `int32` item under a wider endpoint would leave items out.
            for (bound, ty) in [start, end].into_iter().zip(bounds) {
                if !ty.is_some_and(integer_inference::is_machine_integer) {
                    return SurfaceProposition::Refused {
                        message: format!(
                            "the range bound `{}` has no machine integer type here; convert it to one, such as `({} as int32)`",
                            crate::surface::diagnostics::describe_contract_expression(bound),
                            crate::surface::diagnostics::describe_contract_expression(bound),
                        ),
                    };
                }
            }
            let item_type =
                integer_inference::range_item_type(bounds[0], bounds[1]).to_kernel_type();
            SurfaceProposition::Range {
                quantifier,
                item: item.clone(),
                item_type,
                start: self.native_surface_term(start.clone(), typing),
                end: self.native_surface_term(end.clone(), typing),
                body: Box::new(self.elaborate_clause(
                    body,
                    &typing.with_declared(item, range_item_click_type(item_type)),
                )),
            }
        };
        Some(match syntax {
            // A binder hygiene renamed keeps its written spelling.
            SyntaxProposition::ForAll {
                click_type,
                name,
                written_name,
                body,
            }
            | SyntaxProposition::Exists {
                click_type,
                name,
                written_name,
                body,
            } => quantified(
                if matches!(syntax, SyntaxProposition::ForAll { .. }) {
                    Quantifier::All
                } else {
                    Quantifier::Some
                },
                name,
                written_name
                    .as_ref()
                    .map(crate::kernel::BindingName::from)
                    .unwrap_or_else(|| name.kernel_name()),
                click_type,
                body,
            ),
            SyntaxProposition::RangeAll {
                start,
                end,
                item,
                body,
                ..
            } => range(Quantifier::All, start, end, item, body),
            SyntaxProposition::RangeAny {
                start,
                end,
                item,
                body,
                ..
            } => range(Quantifier::Some, start, end, item, body),
            _ => return None,
        })
    }

    /// A function contract clause's Surface, elaborated once before it is
    /// lowered, and the type-inference failure the elaboration recorded.
    pub(super) fn elaborate_contract_clause(
        &self,
        proposition: &SyntaxProposition,
        context: &SpecElaborationContext,
    ) -> (SurfaceProposition, Option<String>) {
        let scope = super::declared_scope::DeclaredScope::of_context(
            &self.declarations,
            context,
            self.retained_states,
        );
        let surface = self.elaborate_clause(proposition, &TypingEnvironment::in_scope(&scope));
        (surface, self.type_inference_failure.take())
    }
}

/// A proof clause the proof driver elaborated from the front end's
/// declarations at its position, with the type-inference failure the
/// elaboration recorded, if any. Lowering lowers this Surface instead of
/// elaborating the clause itself (`design/typed-surface.md`).
#[derive(Clone)]
pub(in crate::surface) struct ElaboratedProofClause {
    pub(super) surface: SurfaceProposition,
    pub(super) failure: Option<String>,
    pub(super) captures: ClauseCaptures,
    reads: BTreeSet<crate::kernel::BindingName>,
}

impl ElaboratedProofClause {
    pub(in crate::surface) fn reads(&self) -> &BTreeSet<crate::kernel::BindingName> {
        &self.reads
    }

    pub(in crate::surface) fn parameter_names(&self) -> BTreeSet<String> {
        self.reads
            .iter()
            .filter_map(|name| name.metadata_name().map(str::to_owned))
            .collect()
    }
}

/// Elaborate a proof clause at its position in `function`: the C names in
/// scope there are `scope`, and the proof binds the Click names in
/// `integer_values` and `algebraic_values`. Every function records the
/// declarations its clauses' names resolve to: the C front end's scopes at
/// each position, and for a function made from a signature the locals it
/// binds by spelling, none for a bare signature.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_proof_clause(
    proposition: &SyntaxProposition,
    function: &crate::languages::interface::ImportedFunction,
    scope: Option<&syntax::CSourceBindings>,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    algebraic_values: &PersistentBinderMap<SpecAlgebraicExpression>,
    values: &PersistentBinderMap<SpecExpression>,
    result_in_scope: bool,
    retained_states: Option<&RecordedStates>,
    current_state: Option<&ExecutionState>,
    definitions: SpecDefinitions<'_>,
) -> ElaboratedProofClause {
    let mut declarations = Declarations::of_function(function);
    declarations.source_bindings = scope.cloned();
    declarations.local_type_state = current_state;
    // A proof clause reads a statement's locals from the state its proof
    // recorded there; it builds no source layout of its own.
    declarations.statement_declarations = None;
    let declared = super::declared_scope::DeclaredScope {
        declarations: &declarations,
        integer_values,
        algebraic_values,
        values: &PersistentBinderMap::default(),
        proof_local_values: values,
        contract_result_in_scope: result_in_scope,
        contract_exception_type: None,
        retained_states,
        point: None,
        entry: false,
        current_state,
    };
    bind_clause(
        proposition,
        &TypingEnvironment::in_scope(&declared),
        &declarations,
        definitions,
        retained_states,
    )
}

/// The parameters of a reusable statement. Only declarations are stored
/// here. No binding depends on an argument value, memory or proof facts.
pub(in crate::surface) struct StatementParameters {
    declarations: Declarations<'static>,
    logical: Vec<(String, ClickType)>,
}

/// A fixed-state input carries the text for errors together with the
/// plan that was elaborated from that text. A caller can borrow a raw
/// clause, but cannot supply an unrelated plan as a lowering option.
#[derive(Clone, Copy)]
pub(in crate::surface) struct ClauseRef<'a> {
    source: &'a SyntaxProposition,
    typed: Option<&'a ElaboratedProofClause>,
    instance: Option<&'a DefinitionInstance<'a>>,
}

impl<'a> From<&'a SyntaxProposition> for ClauseRef<'a> {
    fn from(source: &'a SyntaxProposition) -> Self {
        Self {
            source,
            typed: None,
            instance: None,
        }
    }
}

impl<'a> ClauseRef<'a> {
    pub(in crate::surface) fn source(self) -> &'a SyntaxProposition {
        self.source
    }

    pub(in crate::surface) fn typed(self) -> Option<&'a ElaboratedProofClause> {
        self.typed
    }
}

/// A defining equation with fresh lexical slots. Its declarations and
/// result type are independent of any particular application. Only the
/// argument expressions are typed in the caller's lexical scope.
pub(in crate::surface) struct DefinitionClause {
    source: SyntaxProposition,
    parameters: Vec<(SurfaceBinder, ClickType)>,
    typed: ElaboratedProofClause,
}

pub(in crate::surface) struct DefinitionInstance<'a> {
    clause: &'a DefinitionClause,
    arguments: Vec<&'a SyntaxTerm>,
    captures: ClauseCaptures,
    reads: BTreeSet<crate::kernel::BindingName>,
}

impl DefinitionClause {
    pub(in crate::surface) fn new(
        source: SyntaxProposition,
        parameters: Vec<(SurfaceBinder, ClickType)>,
        definitions: SpecDefinitions<'_>,
    ) -> Self {
        let declarations = StatementParameters::new(&[], BTreeMap::new()).declarations;
        let context = SpecElaborationContext::default();
        let declared =
            super::declared_scope::DeclaredScope::of_context(&declarations, &context, None);
        let mut typing = TypingEnvironment::in_scope(&declared);
        for (name, ty) in &parameters {
            typing.declare(name.clone(), ty.clone());
        }
        let typed = bind_clause(&source, &typing, &declarations, definitions, None);
        Self {
            source,
            parameters,
            typed,
        }
    }

    pub(in crate::surface) fn instantiate<'a>(
        &'a self,
        arguments: Vec<&'a SyntaxTerm>,
    ) -> DefinitionInstance<'a> {
        assert_eq!(arguments.len(), self.parameters.len());
        let mut reads = BTreeSet::new();
        let mut captures = BTreeSet::new();
        for argument in &arguments {
            reads.extend(crate::surface::lowering::contract_expression_read_bindings(
                argument,
            ));
            crate::surface::lowering::collect_contract_expression_referenced_bindings(
                argument,
                &mut captures,
            );
        }
        DefinitionInstance {
            clause: self,
            arguments,
            reads,
            captures: ClauseCaptures::from_bindings(captures),
        }
    }
}

impl DefinitionInstance<'_> {
    pub(in crate::surface) fn as_clause(&self) -> ClauseRef<'_> {
        ClauseRef {
            source: &self.clause.source,
            typed: Some(&self.clause.typed),
            instance: Some(self),
        }
    }
}

impl<'a> ClauseRef<'a> {
    pub(in crate::surface) fn reads(self) -> Option<&'a BTreeSet<crate::kernel::BindingName>> {
        match self.instance {
            Some(application) => Some(&application.reads),
            None => self.typed.map(ElaboratedProofClause::reads),
        }
    }

    pub(super) fn captures(self) -> Option<&'a ClauseCaptures> {
        match self.instance {
            Some(application) => Some(&application.captures),
            None => self.typed.map(|clause| &clause.captures),
        }
    }

    pub(super) fn bind_arguments(
        self,
        lowerer: &mut AnnotationLowerer<'_>,
        context: SpecElaborationContext,
    ) -> Result<SpecElaborationContext, String> {
        let Some(instance) = self.instance else {
            return Ok(context);
        };
        let declarations = lowerer.declarations();
        let declared = super::declared_scope::DeclaredScope::of_context(
            &declarations,
            &context,
            lowerer.retained_states,
        );
        let typing = TypingEnvironment::in_scope(&declared);
        // All operands see the caller. Fresh slot identities are disjoint
        // from any written or generated name in the arguments.
        let mut body = context.clone();
        for ((name, ty), value) in instance.clause.parameters.iter().zip(&instance.arguments) {
            let value = super::definition_argument_value(value, ty);
            let (binding, _) = lowerer
                .with_elaborator(|e| e.native_let_value(&value, Some(ty), &typing))
                .ok_or("could not type the argument of a defining equation")?;
            body = lowerer.let_body_environment(name, &binding, &body)?;
        }
        Ok(body)
    }
}

/// The syntax belongs to the declaration. Type it once, on first use in
/// that declaration's scope. No state-specific result is retained here.
pub(in crate::surface) struct StatementClause {
    source: SyntaxProposition,
    typed: std::sync::OnceLock<ElaboratedProofClause>,
}

impl StatementClause {
    pub(in crate::surface) fn new(source: SyntaxProposition) -> Self {
        Self {
            source,
            typed: std::sync::OnceLock::new(),
        }
    }

    /// Bind an execution clause at its source position. A positionless
    /// operation only has the declarations supplied by its state frame.
    pub(in crate::surface) fn at_site(
        source: SyntaxProposition,
        elaborate: impl FnOnce(&SyntaxProposition) -> Option<ElaboratedProofClause>,
    ) -> Self {
        let typed = elaborate(&source).map(Into::into).unwrap_or_default();
        Self { source, typed }
    }

    pub(in crate::surface) fn source(&self) -> &SyntaxProposition {
        &self.source
    }

    /// A C branch's other reading has the very same names and operand
    /// types. Change just the outer connective, following the written
    /// comparison convention. If elaboration expanded a comparison (for
    /// example into a conjunction of fields), its root is no longer the
    /// written operator and the other clause needs its own elaboration.
    pub(in crate::surface) fn negated(&self) -> Self {
        Self::at_site(
            crate::surface::negate_click_proposition(&self.source),
            |_| {
                let mut bound = self.typed.get()?.clone();
                bound.surface = match (&self.source, bound.surface) {
                    (
                        SyntaxProposition::Comparison { operator, .. },
                        SurfaceProposition::Comparison {
                            kind,
                            left,
                            operator: typed,
                            right,
                        },
                    ) if typed == *operator => SurfaceProposition::Comparison {
                        kind,
                        left,
                        operator: operator.complement()?,
                        right,
                    },
                    (SyntaxProposition::Not(_), SurfaceProposition::Not(body)) => *body,
                    (SyntaxProposition::Not(_) | SyntaxProposition::Comparison { .. }, _) => {
                        return None;
                    }
                    (_, body) => SurfaceProposition::Not(Box::new(body)),
                };
                Some(bound)
            },
        )
    }

    pub(in crate::surface) fn as_clause(&self) -> ClauseRef<'_> {
        ClauseRef {
            source: &self.source,
            typed: self.typed.get(),
            instance: None,
        }
    }
}

impl StatementParameters {
    pub(in crate::surface) fn new(
        parameters: &[FunctionParameter],
        native_types: BTreeMap<String, ClickType>,
    ) -> Self {
        let declarations = Declarations {
            source_bindings: None,
            entry_state: None,
            result_type: ProgramType::Int32,
            entry_values: Default::default(),
            local_type_state: None,
            global_declarations: None,
            program_parameter_types: native_types
                .iter()
                .filter_map(|(name, ty)| {
                    Some((name.clone(), ty.interface_type()?.to_kernel_type()))
                })
                .collect::<BTreeMap<_, _>>()
                .into(),
            click_parameter_types: Arc::new(native_types),
            local_types: Default::default(),
            aggregate_parameters: Default::default(),
            statement_declarations: None,
        };
        let logical = parameters
            .iter()
            .filter(|parameter| !matches!(parameter.click_type(), ClickType::Program(_)))
            .map(|parameter| (parameter.name().to_owned(), parameter.click_type().clone()))
            .collect();
        Self {
            declarations,
            logical,
        }
    }

    pub(in crate::surface) fn native_types(&self) -> &BTreeMap<String, ClickType> {
        &self.declarations.click_parameter_types
    }

    /// Native formals supply pointer and array types. Logical binders
    /// retain their types inside entry and recorded-point reads.
    pub(in crate::surface) fn elaborate<'c>(
        &self,
        clause: &'c StatementClause,
        definitions: SpecDefinitions<'_>,
    ) -> ClauseRef<'c> {
        clause.typed.get_or_init(|| {
            let context = SpecElaborationContext::default();
            let declared = super::declared_scope::DeclaredScope::of_context(
                &self.declarations,
                &context,
                None,
            );
            let mut typing = TypingEnvironment::in_scope(&declared);
            for (name, ty) in &self.logical {
                typing.declare(name.as_str(), ty.clone());
            }
            bind_clause(
                &clause.source,
                &typing,
                &self.declarations,
                definitions,
                None,
            )
        });
        clause.as_clause()
    }
}

fn bind_clause(
    proposition: &SyntaxProposition,
    typing: &TypingEnvironment<'_>,
    declarations: &Declarations<'_>,
    definitions: SpecDefinitions<'_>,
    retained_states: Option<&RecordedStates>,
) -> ElaboratedProofClause {
    let captures = ClauseCaptures::of(proposition);
    let elaborator = Elaborator {
        declarations: declarations.clone(),
        definitions,
        retained_states,
        capture_referenced_names: Some(Arc::clone(&captures.names)),
        type_inference_failure: std::cell::RefCell::new(None),
    };
    let surface = elaborator.elaborate_clause(proposition, typing);
    ElaboratedProofClause {
        surface,
        captures,
        reads: crate::surface::lowering::click_proposition_read_bindings(proposition),
        failure: elaborator.type_inference_failure.take(),
    }
}

impl AnnotationLowerer<'_> {
    /// Lower a proof clause the proof driver elaborated. The failure is held
    /// where in-place elaboration would have left it, as lowering starts.
    pub(super) fn lower_elaborated_proof_clause(
        &mut self,
        clause: &ElaboratedProofClause,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        if let Some(failure) = &clause.failure {
            self.type_inference_failure = Some(failure.clone());
        }
        self.lower_surface_proposition(&clause.surface, environment)
    }
}

/// The type a range item of `item_type` has, as lowering binds it: the
/// click type of a value of that type.
pub(super) fn range_item_click_type(item_type: ProgramType) -> ClickType {
    ClickType::Program(InterfaceType::from(item_type))
}
