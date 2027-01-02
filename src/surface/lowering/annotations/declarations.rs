//! The declarations elaboration and lowering read names' types from: the
//! function's parameters and result, its entry values and states, and the
//! recorded types of locals (`design/typed-surface.md`). A `Declarations`
//! borrows nothing from the lowerer that holds it, so elaboration can read
//! it while the lowerer is in use.
use super::*;

/// The state a clause's names are read in.
#[derive(Clone, Copy)]
pub(super) enum ReadPoint<'a> {
    /// Where the clause stands.
    Current(Option<&'a ExecutionState>),
    /// The state recorded at the point an enclosing `at` names, if any is.
    Recorded(Option<&'a ExecutionState>),
    /// The function's entry, as `old` reads.
    Entry(Option<&'a ExecutionState>),
}

#[derive(Clone)]
pub(super) struct Declarations<'a> {
    pub(super) source_bindings: Option<syntax::CSourceBindings>,
    /// The lowering context's entry state, or `None` for declarations built
    /// from a function alone (`Declarations::of_function`), which answer
    /// globals from `global_declarations`.
    pub(super) entry_state: Option<&'a ExecutionState>,
    pub(super) result_type: ProgramType,
    pub(super) entry_values: Arc<ProgramValueBindings>,
    pub(super) local_type_state: Option<&'a ExecutionState>,
    /// The global and static objects the function declares. Debug builds
    /// check every global type read from the entry state against them; the
    /// lowering contexts that do not have the function yet hold `None`.
    #[cfg_attr(not(debug_assertions), allow(dead_code))]
    pub(super) global_declarations: Option<crate::languages::interface::GlobalDeclarations>,
    pub(super) program_parameter_types: Arc<BTreeMap<String, ProgramType>>,
    /// The declared types of a theorem's native parameters, by name.
    pub(super) click_parameter_types: Arc<BTreeMap<String, ClickType>>,
    /// Typed local declarations, shared with the importing frontend.
    pub(super) local_types: Arc<BTreeMap<crate::kernel::BindingName, InterfaceType>>,
    /// The parameters the function takes by value as aggregates: an access
    /// through one projects its entry value rather than reading memory.
    pub(super) aggregate_parameters: Arc<BTreeSet<String>>,
    /// The declarations in scope at each of the function's statements, where
    /// a contract clause can name a body local under `at(region(N), ..)`.
    pub(super) statement_declarations: Option<StatementDeclarations<'a>>,
}

/// The declarations the front end recorded in scope at each statement of a
/// function, read through its source layout. The layout is built once, the
/// first time a clause names a body local at a statement point.
#[derive(Clone)]
pub(super) struct StatementDeclarations<'a> {
    function: &'a crate::languages::interface::ImportedFunction,
    layout: Arc<std::sync::OnceLock<Option<SourceExecutionLayout>>>,
}

impl<'a> StatementDeclarations<'a> {
    pub(super) fn of(function: &'a crate::languages::interface::ImportedFunction) -> Self {
        Self {
            function,
            layout: Arc::default(),
        }
    }

    pub(super) fn with_layout(
        function: &'a crate::languages::interface::ImportedFunction,
        layout: SourceExecutionLayout,
    ) -> Self {
        Self {
            function,
            layout: Arc::new(std::sync::OnceLock::from(Some(layout))),
        }
    }

    /// The declared object type of the local `name` names at every point of
    /// statement region `region`.
    pub(super) fn local_type(&self, region: usize, name: &str) -> Option<ProgramType> {
        self.layout()?
            .region_declaration(region, name)?
            .program_type()
    }

    /// The function's source layout, built the first time it is asked for.
    pub(super) fn layout(&self) -> Option<&SourceExecutionLayout> {
        self.layout
            .get_or_init(|| SourceExecutionLayout::for_function(self.function).ok())
            .as_ref()
    }
}

impl<'a> AnnotationLowerer<'a> {
    /// The lowerer's declarations, as a value independent of the lowerer.
    pub(super) fn declarations(&self) -> Declarations<'a> {
        Declarations {
            source_bindings: self.source_bindings.clone(),
            entry_state: Some(self.entry_state),
            result_type: self.result_type,
            entry_values: self.entry_values.clone(),
            local_type_state: self.local_type_state,
            global_declarations: self.global_declarations.clone(),
            program_parameter_types: self.program_parameter_types.clone(),
            click_parameter_types: self.click_parameter_types.clone(),
            local_types: self.local_types.clone(),
            aggregate_parameters: self.aggregate_parameters.clone(),
            statement_declarations: None,
        }
    }
}

impl<'a> Declarations<'a> {
    /// The declarations of `function` alone, with no lowering context: its
    /// parameters, result and pointer elements, its global and static
    /// objects, and the locals in scope at each of its statements. What a
    /// function contract's clauses can name.
    pub(super) fn of_function(function: &'a crate::languages::interface::ImportedFunction) -> Self {
        Self::of_function_with_layout(function, None)
    }

    pub(super) fn of_function_with_layout(
        function: &'a crate::languages::interface::ImportedFunction,
        source_layout: Option<&SourceExecutionLayout>,
    ) -> Self {
        Declarations {
            source_bindings: None,
            entry_state: None,
            // A struct result is the pointer to its storage, as the
            // function's contract lowering types it.
            result_type: function.return_type().kernel_result_type(),
            entry_values: Default::default(),
            local_type_state: None,
            program_parameter_types: function
                .parameters()
                .iter()
                .map(|parameter| {
                    (
                        parameter.name().to_string(),
                        parameter.interface_type().to_kernel_type(),
                    )
                })
                .collect::<BTreeMap<_, _>>()
                .into(),
            click_parameter_types: Default::default(),
            global_declarations: Some(function.global_declarations()),
            local_types: function.shared_local_types(),
            aggregate_parameters: function
                .parameters()
                .iter()
                .filter(|parameter| parameter.is_struct_value())
                .map(|parameter| parameter.name().to_string())
                .collect::<BTreeSet<_>>()
                .into(),
            statement_declarations: Some(match source_layout {
                Some(layout) => StatementDeclarations::with_layout(function, layout.clone()),
                None => StatementDeclarations::of(function),
            }),
        }
    }
}

impl Declarations<'_> {
    /// The state whose bindings type a name read at `read`.
    fn read_state<'s>(&'s self, read: ReadPoint<'s>) -> Option<&'s ExecutionState> {
        match read {
            ReadPoint::Current(_) => self.local_type_state,
            ReadPoint::Recorded(state) => state.or(self.local_type_state),
            ReadPoint::Entry(state) => state.or(self.entry_state),
        }
    }

    /// The C object `name` spells where `read` reads it. A state knows the
    /// locals and hiding statics visible in it: after a block's last statement
    /// those are still the block's, which the next statement's `source_bindings` no longer have.
    pub(super) fn source_binding(
        &self,
        name: crate::kernel::BindingName,
        read: ReadPoint<'_>,
    ) -> crate::kernel::BindingName {
        let Some(source) = name.named() else {
            return name;
        };
        let (state, elsewhere) = match read {
            ReadPoint::Current(state) => (state, false),
            ReadPoint::Recorded(state) => (state, state.is_some()),
            ReadPoint::Entry(state) => (state.or(self.entry_state), true),
        };
        if let Some(binding) = state.and_then(|state| state.locals().visible_declaration(source)) {
            return binding.clone();
        }
        // A fixed-state proof captures the current value of a local whose
        // spelling the earlier state does not bind. Resolve its declaration
        // in the same scope, including frontends with no statement bindings.
        let captured = if elsewhere {
            self.local_type_state
                .and_then(|state| state.locals().visible_declaration(source))
        } else {
            None
        };
        let declared = captured.or_else(|| {
            self.source_bindings
                .as_ref()?
                .get(source)
                .map(|(_, binding)| binding)
        });
        match declared {
            // The state read elsewhere is before this position's declaration,
            // so the name is the parameter or global it hides, if it hides one.
            Some(_) if elsewhere && self.declared_outside_body(source) => name,
            Some(binding) => binding.clone(),
            None => name,
        }
    }

    /// Whether `source` names a parameter, a global or a static.
    fn declared_outside_body(&self, source: &str) -> bool {
        let name = crate::kernel::BindingName::Named(source.to_owned());
        self.program_parameter_types.contains_key(source)
            || (self.entry_state).is_some_and(|state| state.locals().binds(name.clone()))
            || (self.global_declarations.as_ref()).is_some_and(|globals| globals.declares(&name))
    }

    pub(super) fn declared_pointer_element_type(
        &self,
        name: impl Into<crate::kernel::BindingName>,
        read: ReadPoint<'_>,
    ) -> Option<ProgramType> {
        let name = self.source_binding(name.into(), read);
        if name == crate::kernel::CONTRACT_RESULT {
            return self.result_type.subscript_type();
        }
        // A resolved local carries its declared type when lowering recorded
        // one; a local named by selector (`f.statement(3).local(word)`) may
        // not, and then reads its type from the state that declares it.
        if name.unresolved_name().is_none()
            && let Some(element) = name.program_type().and_then(ProgramType::subscript_type)
        {
            return Some(element);
        }
        self.read_state(read)
            .and_then(|state| {
                state
                    .local_object_type(&name)
                    .and_then(|ty| ty.pointee_type())
                    // A local array, such as `char tmp[12]`, is indexed by
                    // its element type, as a fixed-state proof reads it.
                    .or_else(|| state.locals().array_object_element_type(&name))
            })
            .or_else(|| {
                name.metadata_in(self.program_parameter_types.as_ref())
                    .copied()
                    .and_then(ProgramType::subscript_type)
            })
            // Theorem parameters retain the complete pointer type too.
            .or_else(|| {
                name.metadata_in(self.click_parameter_types.as_ref())
                    .and_then(ClickType::interface_type)
                    .and_then(|ty| ty.to_kernel_type().pointee_type())
            })
            // A local the front end declared with one pointer or array type,
            // such as a Rust reference `byte: &u8` or fixed array `a: [u32; 4]`,
            // steps by its element type where no state at hand holds it.
            .or_else(|| {
                self.local_types
                    .get(&name)
                    .map(|ty| ty.to_kernel_type())
                    .and_then(ProgramType::subscript_type)
            })
    }

    /// The declared C type of a parameter or local named in a clause, from
    /// its typed entry value or the live declaration state.
    pub(super) fn c_variable_type(
        &self,
        name: impl Into<crate::kernel::BindingName>,
        read: ReadPoint<'_>,
    ) -> Option<ProgramType> {
        let name = self.source_binding(name.into(), read);
        if name == crate::kernel::CONTRACT_RESULT {
            return Some(self.result_type);
        }
        if name.unresolved_name().is_none() {
            return name.program_type();
        }
        name.metadata_in(self.program_parameter_types.as_ref())
            .copied()
            .or_else(|| self.local_types.get(&name).map(|ty| ty.to_kernel_type()))
            .or_else(|| {
                name.metadata_name()
                    .and_then(|name| self.entry_values.get_retained(name))
                    .map(|value| value.program_type())
            })
            .or_else(|| match self.entry_state {
                Some(entry_state) => entry_state
                    .locals()
                    .get(&name)
                    .map(|value| value.program_type()),
                // The entry of a function's declarations binds its globals
                // and statics.
                None => self
                    .global_declarations
                    .as_ref()
                    .and_then(|declarations| declarations.object_type(&name)),
            })
            .or_else(|| {
                self.read_state(read)
                    .and_then(|state| state.local_object_type(&name))
            })
            // A state holds a global once the entry binds it. The declaration
            // gives its type before that.
            .or_else(|| self.global_declarations.as_ref()?.object_type(&name))
    }

    /// The C type of C name `name`, a parameter, local or `result`, unless a
    /// spec binding shadows it.
    pub(super) fn program_name_type(
        &self,
        name: impl Into<crate::kernel::BindingName>,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        let name = name.into();
        // A scope closed to the function's declarations types only the
        // names it binds.
        if typing.hides_declarations() {
            return typing
                .program_binding_click_type(&name)
                .and_then(|ty| ty.interface_type())
                .map(|ty| ty.to_kernel_type());
        }
        // Where C names resolve through the bindings in scope, a binder the
        // clause declares hides the C declaration of the same spelling, as a
        // proof clause's free C names resolve and its bound ones do not.
        if self.source_bindings.is_some() && typing.declares(&name) {
            return None;
        }
        // An exceptional postcondition's `exception` names the thrown value,
        // which lowering binds by that spelling.
        if name.is_named("exception")
            && let Some(exception_type) = typing.contract_exception_type()
        {
            return Some(exception_type);
        }
        let name = self.source_binding(name, typing.read_point());
        if name == crate::kernel::CONTRACT_RESULT {
            return Some(self.result_type);
        }
        if matches!(name, crate::kernel::BindingName::Generated(_)) {
            return typing
                .program_binding_click_type(&name)
                .and_then(|ty| ty.interface_type())
                .map(|ty| ty.to_kernel_type());
        }
        if name.reference_referent().is_some() {
            return declared_value_type(&name)
                .or_else(|| {
                    name.metadata_in(self.program_parameter_types.as_ref())
                        .copied()
                })
                .or_else(|| {
                    name.metadata_name()
                        .and_then(|name| self.entry_values.get_retained(name))
                        .map(|value| value.program_type())
                })
                .or_else(|| {
                    self.read_state(typing.read_point())
                        .and_then(|state| state.locals().get(&name))
                        .map(|value| value.program_type())
                })
                // A reference is never reseated, so its carrier has the type
                // its entry binding has, after the call's locals are gone.
                .or_else(|| {
                    self.entry_state
                        .and_then(|state| state.locals().get(&name))
                        .map(|value| value.program_type())
                })
                .or_else(|| typing.point_reference_type(&name));
        }
        if name.unresolved_name().is_none() {
            return declared_value_type(&name);
        }
        if typing.binding_is_algebraic(&name) {
            return None;
        }
        if name.is_named("result") {
            Some(self.result_type)
        } else {
            name.metadata_in(self.program_parameter_types.as_ref())
                .copied()
                .or_else(|| self.local_types.get(&name).map(|ty| ty.to_kernel_type()))
                .or_else(|| {
                    name.metadata_name()
                        .and_then(|name| self.entry_values.get_retained(name))
                        .map(|value| value.program_type())
                        .or_else(|| {
                            self.read_state(typing.read_point())
                                .and_then(|state| state.locals().get(&name))
                                .map(|value| value.program_type())
                        })
                        // A name bound to a value in this context: a fixed state's
                        // local, including one that keeps an enum in memory.
                        .or_else(|| typing.bound_enum_value_type(&name))
                        // Inside `at`, a local of the state that point reads,
                        // including one out of scope at the clause's own point.
                        .or_else(|| typing.point_local_type(name.named()?))
                        // A global or static scalar has its declared type.
                        .or_else(|| self.global_object_type(&name))
                        // A global array names its first element.
                        .or_else(|| {
                            self.global_declarations
                                .as_ref()?
                                .array_element_type(&name)
                                .map(ProgramType::ptr)
                        })
                })
        }
    }

    /// The declared slice type of the slice `slice` names: a Rust slice
    /// parameter or local, or a slice value (`design/rust-slice-values.md`,
    /// step 3b).
    pub(super) fn slice_expression_type(
        &self,
        slice: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        let slice_type = match slice {
            ProgramExpression::Variable(name) => {
                let binding = self.source_binding(name.clone(), typing.read_point());
                binding
                    .program_type()
                    .or_else(|| {
                        name.metadata_in(self.program_parameter_types.as_ref())
                            .copied()
                    })
                    .or_else(|| {
                        name.metadata_name()
                            .and_then(|name| self.entry_values.get_retained(name))
                            .map(|value| value.program_type())
                    })
                    .or_else(|| {
                        self.read_state(typing.read_point())
                            .and_then(|state| state.local_object_type(&binding))
                    })
                    .or_else(|| self.program_name_type(name.clone(), typing))
                    // A slice local read at a recorded point, `at(p,
                    // view[0])`, is the slice that point's state binds it
                    // to, though no local of the current state declares it
                    // (`design/rust-slice-values.md`, step 3c-i). A scope
                    // read from declarations alone binds no value there, and
                    // answers with the local that point's state declares.
                    .or_else(|| {
                        typing
                            .program_binding_click_type(name)?
                            .interface_type()
                            .map(|interface_type| interface_type.to_kernel_type())
                    })
                    .or_else(|| typing.point_local_type(name.named()?))
            }
            ProgramExpression::Value(literal_value)
                if let Some(pointer) = literal_value.value().pointer() =>
            {
                Some(pointer.program_type())
            }
            _ => None,
        }?;
        slice_type.is_slice_pointer().then_some(slice_type)
    }

    pub(super) fn program_expression_array_element_type(
        &self,
        expression: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        if matches!(expression, ProgramExpression::Variable(name) if name.is_named("result"))
            && typing.contract_result_in_scope()
        {
            return self.program_expression_array_element_type(
                &ProgramExpression::Variable(crate::kernel::CONTRACT_RESULT),
                typing,
            );
        }
        match expression {
            // The operand's declaration is available even when no caller
            // has bound the result and its constructor remains unknown.
            ProgramExpression::EnumField { .. } | ProgramExpression::EnumProject { .. } => {
                crate::kernel::program_expression::projected_value_type(expression, |base| {
                    match base {
                        ProgramExpression::Variable(name) => self.program_name_type(name, typing),
                        _ => None,
                    }
                })?
                .pointee_type()
            }
            ProgramExpression::Value(literal_value)
                if let Some(pointer) = literal_value.value().pointer() =>
            {
                pointer.program_type().pointee_type()
            }
            // A string literal's elements are its plain `char`, as the state
            // the scope reads records it; a literal exists from entry, so
            // the entry state answers where that state is not at hand.
            ProgramExpression::StringLiteral(identity) => typing
                .point_string_literal_element_type(identity)
                .or_else(|| {
                    self.entry_state?
                        .literal_values
                        .get(identity)?
                        .program_type()
                        .pointee_type()
                }),
            ProgramExpression::AddressOf(target)
            | ProgramExpression::CheckedObjectAddress(_, target) => match target.as_ref() {
                ProgramExpression::TypedLoad { value_type, .. } => Some(*value_type),
                ProgramExpression::Variable(name) => {
                    // A record parameter has an address-backed private copy.
                    // A proof can bind its value to that address. Taking the
                    // address of the place still points to the declared record.
                    let binding = self.source_binding(name.clone(), typing.read_point());
                    binding
                        .named()
                        .and_then(|name| typing.aggregate_local_type(name))
                        .filter(|ty| ty.record_name().is_some())
                        .or_else(|| {
                            self.read_state(typing.read_point())
                                .or(self.entry_state)?
                                .locals()
                                .aggregate_layout(&binding)?
                                .record_type()
                        })
                        .or_else(|| self.c_variable_type(name, typing.read_point()))
                        .or_else(|| typing.point_local_type(name.named()?))
                }
                // `&p[i]` and `&*p` point at `p`'s element: `*&p[i]` reads
                // what `p[i]` reads, not an `int32`.
                ProgramExpression::Index(base, _) | ProgramExpression::Load(base) => {
                    self.program_expression_array_element_type(base, typing)
                }
                _ => None,
            },
            ProgramExpression::Cast { target_type, .. } => target_type.pointee_type(),
            // A slice's data pointer, `s.as_ptr()`, points at its element
            // (`design/rust-slice-values.md`, step 3b).
            ProgramExpression::SliceData(slice) => {
                match self.slice_expression_type(slice, typing)? {
                    element @ ProgramType::Pointer(
                        interned!(ProgramType::Slice(_) | ProgramType::Str),
                    ) => element.slice_element(),
                    _ => None,
                }
            }
            ProgramExpression::Variable(name) => typing
                .bound_array_element_type(name)
                .or_else(|| self.declared_pointer_element_type(name, typing.read_point()))
                .or_else(|| {
                    (name == &crate::kernel::CONTRACT_RESULT)
                        .then(|| self.result_type.pointee_type())
                        .flatten()
                })
                // A global or static array is indexed by its element type.
                .or_else(|| {
                    let Some(entry_state) = self.entry_state else {
                        return self.declared_global(
                            name,
                            crate::languages::interface::GlobalDeclarations::array_element_type,
                        );
                    };
                    let from_state = entry_state.global_array_element_type(name);
                    self.check_declared_global(
                        name,
                        from_state,
                        crate::languages::interface::GlobalDeclarations::array_element_type,
                    );
                    from_state
                })
                // A C++ reference's carrier is declared as a pointer to its
                // referent.
                .or_else(|| {
                    name.reference_referent()?;
                    self.c_variable_type(name.clone(), typing.read_point())
                        .and_then(ProgramType::pointee_type)
                        .or_else(|| typing.point_reference_pointee(name))
                })
                // A pointer global reads at its declared pointee.
                .or_else(|| {
                    let Some(entry_state) = self.entry_state else {
                        return self
                            .declared_global(
                                name,
                                crate::languages::interface::GlobalDeclarations::object_type,
                            )
                            .and_then(ProgramType::pointee_type);
                    };
                    let from_state = entry_state.global_object_type(name);
                    self.check_declared_global(
                        name,
                        from_state,
                        crate::languages::interface::GlobalDeclarations::object_type,
                    );
                    from_state.and_then(ProgramType::pointee_type)
                })
                .or_else(|| typing.bound_pointer_pointee_type(name)),
            ProgramExpression::TypedLoad { value_type, .. } => value_type.subscript_type(),
            ProgramExpression::PointerOffsetBytes { pointer, .. }
            | ProgramExpression::Subobject { pointer, .. } => {
                self.program_expression_array_element_type(pointer, typing)
            }
            ProgramExpression::Add(left, right) => self
                .program_expression_array_element_type(left, typing)
                .or_else(|| self.program_expression_array_element_type(right, typing)),
            ProgramExpression::Subtract(left, _) => {
                self.program_expression_array_element_type(left, typing)
            }
            // `*pp` and `pp[i]` hold `pp`'s pointer element, which points at
            // that pointer's pointee.
            ProgramExpression::Load(pointer) | ProgramExpression::Index(pointer, _) => self
                .program_expression_array_element_type(pointer, typing)
                .and_then(ProgramType::pointee_type),
            _ => None,
        }
    }

    /// Debug builds: the type the entry state gives a global or static
    /// object is the type the function declares for it, so the declarations
    /// can answer in its place (`design/typed-surface.md`). Not checked in a
    /// lowering context that does not have the function's declarations yet.
    #[cfg_attr(not(debug_assertions), allow(unused_variables))]
    fn check_declared_global(
        &self,
        name: &crate::kernel::BindingName,
        from_state: Option<ProgramType>,
        declared: fn(
            &crate::languages::interface::GlobalDeclarations,
            &crate::kernel::BindingName,
        ) -> Option<ProgramType>,
    ) {
        #[cfg(debug_assertions)]
        if let Some(declarations) = &self.global_declarations {
            crate::instrumentation::uncharged_debug_check(|| {
                assert_eq!(
                    declared(declarations, name),
                    from_state,
                    "global `{name}`: the type the function declares is not the type its entry state gives"
                );
            });
        }
    }

    /// A global's or static's declared type from `global_declarations`.
    fn declared_global(
        &self,
        name: &crate::kernel::BindingName,
        declared: fn(
            &crate::languages::interface::GlobalDeclarations,
            &crate::kernel::BindingName,
        ) -> Option<ProgramType>,
    ) -> Option<ProgramType> {
        declared(self.global_declarations.as_ref()?, name)
    }

    /// The type of the global or static object `name`: the entry state's,
    /// or the declared one when there is no entry state.
    /// Whether a C object of the spelling `name` is declared here, whatever
    /// its type: a parameter, a local of the entry or current state, or a
    /// global or static object. An object with no scalar type, such as an
    /// array of structs, is declared although no type answers for it.
    pub(super) fn declares_c_object(&self, name: &str, read: ReadPoint<'_>) -> bool {
        let name = self.source_binding(crate::kernel::BindingName::Named(name.to_owned()), read);
        let spelled = |map: &BTreeMap<String, ProgramType>| {
            name.named()
                .is_some_and(|spelling| map.contains_key(spelling))
        };
        spelled(&self.program_parameter_types)
            || self.local_types.contains_key(&name)
            || [self.entry_state, self.local_type_state]
                .into_iter()
                .flatten()
                .any(|state| state.locals().binds(name.clone()))
            || self
                .global_declarations
                .as_ref()
                .is_some_and(|globals| globals.declares(&name))
    }

    /// Whether `name` is a global or static aggregate, which a C name reads
    /// as a `uint8` pointer to its storage, as evaluation reads any
    /// aggregate object.
    pub(super) fn global_record_type(&self, name: &str) -> Option<ProgramType> {
        self.global_declarations.as_ref()?.record_type(&name.into())
    }

    pub(super) fn global_object_type(
        &self,
        name: &crate::kernel::BindingName,
    ) -> Option<ProgramType> {
        match self.entry_state {
            Some(entry_state) => entry_state.global_object_type(name.clone()),
            None => self.declared_global(
                name,
                crate::languages::interface::GlobalDeclarations::object_type,
            ),
        }
    }

    /// Whether an access through the C name `name` projects an aggregate's
    /// entry value: a by-value aggregate parameter, or a name the entry
    /// state binds as an aggregate.
    pub(super) fn is_aggregate_root(&self, name: &str) -> bool {
        self.aggregate_parameters.contains(name)
            || self.entry_state.is_some_and(|entry_state| {
                let binding = crate::kernel::BindingName::Named(name.to_owned());
                entry_state
                    .locals()
                    .aggregate_layout(binding.clone())
                    .is_some()
                    && entry_state
                        .locals()
                        .array_object_element_type(binding)
                        .is_none()
            })
    }

    /// Whether an index through the projection root `root` may project an
    /// aggregate's entry value, as lowering decides for `root[i]`. Only the
    /// carrier of a reference parameter to a scalar is known not to, from
    /// its declaration alone, so elaboration answers it alike with or
    /// without an entry state; the entry state, where there is one, agrees.
    pub(super) fn may_project_aggregate(&self, root: &crate::kernel::BindingName) -> bool {
        // A generated binder names a proof value, never a C object.
        if matches!(root, crate::kernel::BindingName::Generated(_)) {
            return false;
        }
        if !self.is_scalar_reference_parameter_carrier(root) {
            return true;
        }
        debug_assert!(
            self.entry_state
                .is_none_or(|entry_state| entry_state.locals().aggregate_layout(root).is_none()),
            "a scalar reference parameter's carrier has no aggregate layout"
        );
        false
    }

    /// Whether `root` carries a reference parameter whose referent is a
    /// scalar: the parameter is a typed pointer to no struct.
    fn is_scalar_reference_parameter_carrier(&self, root: &crate::kernel::BindingName) -> bool {
        let Some(referent) = root
            .reference_referent()
            .and_then(|referent| referent.named())
        else {
            return false;
        };
        self.program_parameter_types
            .get(referent)
            .and_then(|ty| ty.pointee_type())
            .is_some_and(|ty| ty.struct_name().is_none())
    }

    /// The element type of the global or static array `name`: the entry
    /// state's, or the declared one when there is no entry state.
    pub(super) fn global_array_element_type(
        &self,
        name: &crate::kernel::BindingName,
    ) -> Option<ProgramType> {
        match self.entry_state {
            Some(entry_state) => entry_state.global_array_element_type(name),
            None => self.declared_global(
                name,
                crate::languages::interface::GlobalDeclarations::array_element_type,
            ),
        }
    }
}

/// The type the C declaration `name` resolves to has as a value in an
/// expression: an array names a pointer to its first element, as does a
/// struct-valued parameter, whose value is the pointer to its storage. A
/// struct-valued local has no scalar value.
fn declared_value_type(name: &crate::kernel::BindingName) -> Option<ProgramType> {
    if let Some(referent) = name.reference_referent() {
        return referent.program_type().filter(|ty| ty.is_thin_pointer());
    }
    let ty = name.program_type()?;
    if ty.is_thin_pointer() {
        return Some(ty);
    }
    if let ProgramType::Struct(_) = ty {
        return name.local_id()?.is_parameter().then(|| ty.ptr());
    }
    match ty.array_element_type() {
        Some(element) => Some(element.ptr()),
        None => Some(ty),
    }
}
