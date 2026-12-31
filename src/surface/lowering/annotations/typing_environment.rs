//! The typing environment elaboration reads (`design/typed-surface.md`).
//!
//! Elaboration decides kinds from the types of the names in scope. A name
//! bound inside the proposition being elaborated (a quantifier, a `let`, a
//! match arm) has the type its declaration gives it, recorded in `binders`.
//! A name bound outside it (a parameter, a theorem argument, a proof local)
//! is looked up through the typing methods of `SpecElaborationContext`.
//! A lexical variable carries its type and a captured expression supplies
//! its own.
//!
//! A binder shadows an outer name of the same spelling, as lowering's own
//! scoping removes the outer entry when it binds one.
use super::*;
use declarations::ReadPoint;

/// What elaboration may ask about the names bound outside the proposition it
/// elaborates: their types, and the two facts about the clause's position
/// that name resolution needs. Elaboration reads outer names only through
/// this, so it does not depend on how a scope knows the answers. The
/// lowering context answers from the values lowering bound the names to; a
/// scope built from declarations can answer with no kernel at all.
/// What a scope at another program point is built from: the function's
/// entry values and entry point, its recorded states, and the names a
/// capture reads.
pub(super) struct PointInputs<'a> {
    pub(super) entry_values: &'a ProgramValueBindings,
    /// `None` for a scope built from a function's declarations alone, whose
    /// `old(..)` reads the same declarations.
    pub(super) entry_state: Option<&'a ExecutionState>,
    /// The state the clause's own names are read at.
    pub(super) current_state: Option<&'a ExecutionState>,
    pub(super) retained_states: Option<&'a RecordedStates>,
    pub(super) capture_referenced_names: Option<&'a BTreeSet<String>>,
}

pub(super) trait TypeScope {
    /// The type a name has.
    fn binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType>;
    /// The type of a name bound to an algebraic value.
    fn algebraic_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType>;
    /// Whether a name is bound to an Integer.
    fn is_integer_binding(&self, name: &dyn crate::surface::binders::BinderKey) -> bool;
    /// Whether a name is bound to an algebraic value.
    fn binding_is_algebraic(&self, name: &dyn crate::surface::binders::BinderKey) -> bool;
    /// The element type of a name bound to an array reference.
    fn bound_array_element_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType>;
    /// The pointee type of a name bound to a pointer.
    fn bound_pointer_pointee_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType>;
    /// The program type of a name bound to an enum or library value.
    fn bound_enum_value_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType>;
    /// Whether lowering binds the name to a value here: a fixed state's
    /// current local, or the index of a fold lowered from its Syntax form.
    /// Such a name is not unbound even where no declaration types it.
    fn binds_value(&self, name: &dyn crate::surface::binders::BinderKey) -> bool;
    /// The type of a name read as a program binding.
    fn program_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType>;
    /// What the pointer a C name is directly bound to steps by: a resolved
    /// local's current pointer, or a pointer value the name is bound to.
    fn bound_pointer_type(&self, name: &crate::kernel::BindingName) -> Option<ProgramType>;
    /// Whether the program object `object`, such as the copy a call
    /// receives for a by-value parameter, lives where this scope reads: not
    /// in a recorded state that does not bind it, nor in a function
    /// contract or a postcondition, read at the function's entry or exit.
    fn object_lives(&self, _object: &crate::kernel::BindingName) -> bool {
        true
    }
    /// Type of the place an aggregate local occupies at this point.
    fn aggregate_local_type(&self, _name: &str) -> Option<ProgramType> {
        None
    }
    /// This scope at the function's entry, as `old(..)` reads its operand.
    fn at_entry(&self, inputs: &PointInputs<'_>) -> Result<Box<dyn TypeScope + '_>, String>;
    /// This scope at the recorded state `selector` names, as
    /// `at(selector, ..)` reads its operand; `None` when no state is
    /// recorded there.
    fn at_point(
        &self,
        selector: &ProgramPointSelector,
        inputs: &PointInputs<'_>,
    ) -> Result<Option<Box<dyn TypeScope + '_>>, String>;
    /// The state this scope reads C names in; see `ReadPoint`.
    fn read_point(&self) -> ReadPoint<'_> {
        ReadPoint::Current(None)
    }
    /// The call whose result `result` and region results name here.
    fn call_result_point(&self) -> Option<&ProgramPointSelector>;
    /// Whether bare `result` names the contract's return value here.
    fn contract_result_in_scope(&self) -> bool;
    /// Whether the scope is closed to the C declarations of the function
    /// being lowered, as a predicate's body is: its names are its
    /// parameters alone.
    fn hides_declarations(&self) -> bool {
        false
    }
    /// The pointee of a proof local bound to a captured pointer value: the
    /// local shadows any declaration of its name.
    fn proof_local_pointee_type(
        &self,
        _name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        None
    }
    /// The pointee of the contract result's value, where it is bound to a
    /// pointer.
    fn contract_result_pointee_type(&self) -> Option<ProgramType> {
        None
    }
    /// The type of the exception bare `exception` names here, in an
    /// exceptional postcondition.
    fn contract_exception_type(&self) -> Option<ProgramType> {
        None
    }
    /// The declared object type of the C local `name` at the recorded
    /// program point this scope reads, where it is one: a local out of
    /// scope at the clause's own point, or a callee's, named under `at`.
    fn point_local_type(&self, _name: &str) -> Option<ProgramType> {
        None
    }
    /// The element type of the C local array `name` at the recorded program
    /// point this scope reads, where it is one.
    fn point_local_array_element_type(&self, _name: &str) -> Option<ProgramType> {
        None
    }
    /// The declared pointer type of the C++ reference carrier `carrier`, from
    /// the state this scope reads, where that state holds the carrier.
    fn point_reference_type(&self, _carrier: &crate::kernel::BindingName) -> Option<ProgramType> {
        None
    }
    /// The element type of the C string literal `identity`, from the state
    /// this scope reads, where that state holds the literal.
    fn point_string_literal_element_type(
        &self,
        _identity: &crate::kernel::StringLiteralId,
    ) -> Option<ProgramType> {
        None
    }
}

/// The lowering context answers from the values lowering bound each name to,
/// with the lookups elaboration used before this boundary existed.
impl TypeScope for SpecElaborationContext {
    fn aggregate_local_type(&self, name: &str) -> Option<ProgramType> {
        Some(
            self.reference_state
                .as_ref()?
                .locals()
                .aggregate_layout(name)?
                .program_type(),
        )
    }
    fn object_lives(&self, object: &crate::kernel::BindingName) -> bool {
        match &self.reference_state {
            Some(state) => state.locals().binds(object.clone()),
            None => !self.function_contract && !self.contract_result_in_scope,
        }
    }
    fn binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        Self::binding_click_type(self, name)
    }
    fn algebraic_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        Self::algebraic_binding_click_type(self, name)
    }
    fn is_integer_binding(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.integer_values.contains_key(name)
    }
    fn binding_is_algebraic(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        Self::binding_is_algebraic(self, name)
    }
    fn bound_array_element_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        Self::bound_array_element_type(self, name)
    }
    fn bound_pointer_pointee_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        Self::bound_pointer_pointee_type(self, name)
    }
    fn bound_enum_value_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        Self::bound_enum_value_type(self, name)
    }
    fn binds_value(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.values.get(name).is_some()
    }
    fn program_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        Self::program_binding_click_type(self, name)
    }
    fn bound_pointer_type(&self, name: &crate::kernel::BindingName) -> Option<ProgramType> {
        binding_pointer_type(
            name,
            || self.reference_state.as_ref()?.local_object_type(name),
            || match name.named_in(&self.values) {
                Some(SpecBinding::Variable(Some(ty))) if ty.is_pointer() => {
                    Some(ty.to_kernel_type())
                }
                Some(SpecBinding::Expression(SpecExpression::Value(value))) => value
                    .value()
                    .pointer()
                    .map(|pointer| pointer.program_type()),
                _ => None,
            },
        )
    }
    fn read_point(&self) -> ReadPoint<'_> {
        match self.reference_state.as_ref() {
            Some(state) => ReadPoint::Recorded(Some(state)),
            None if self.at_function_entry && !self.function_contract => ReadPoint::Entry(None),
            None => ReadPoint::Current(None),
        }
    }
    fn at_entry(&self, inputs: &PointInputs<'_>) -> Result<Box<dyn TypeScope + '_>, String> {
        Ok(Box::new(self.old_state(
            inputs.entry_values,
            inputs.entry_state,
            inputs.current_state,
        )?))
    }
    fn at_point(
        &self,
        selector: &ProgramPointSelector,
        inputs: &PointInputs<'_>,
    ) -> Result<Option<Box<dyn TypeScope + '_>>, String> {
        Ok(point_environment(
            selector,
            self,
            inputs.retained_states,
            inputs.entry_values,
            inputs.current_state,
            inputs.capture_referenced_names,
        )?
        .map(|scope| Box::new(scope) as Box<dyn TypeScope>))
    }
    fn call_result_point(&self) -> Option<&ProgramPointSelector> {
        self.call_result_point.as_ref()
    }
    fn contract_result_in_scope(&self) -> bool {
        self.contract_result_in_scope
    }
    fn hides_declarations(&self) -> bool {
        self.hides_declarations
    }
    fn proof_local_pointee_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        super::bound_value_pointee_type(self.proof_local_values.get(name)?)
    }
    /// A local of the state this context reads, as the declarations' scope
    /// answers it: an object local's declared type, or the type of the
    /// value a held-value local keeps in memory.
    fn point_local_type(&self, name: &str) -> Option<ProgramType> {
        let state = self.reference_state.as_ref()?;
        state
            .local_object_type(name)
            .or_else(|| state.locals().held_value_local(name).map(|(ty, _)| ty))
    }
    fn point_reference_type(&self, carrier: &crate::kernel::BindingName) -> Option<ProgramType> {
        self.reference_state
            .as_ref()?
            .locals()
            .get(carrier)
            .map(|value| value.program_type())
    }
    fn contract_exception_type(&self) -> Option<ProgramType> {
        self.values
            .contains_key("exception")
            .then_some(self.contract_exception_type)
            .flatten()
    }
    fn contract_result_pointee_type(&self) -> Option<ProgramType> {
        self.contract_result
            .as_ref()?
            .value()
            .pointer()?
            .program_type()
            .pointee_type()
    }
}

/// An outer scope with no names in it: every name a typing environment over
/// it knows is one it binds with a declared type. Elaboration over it reads
/// nothing lowering built.
#[cfg(test)]
pub(super) struct NoOuterNames;

#[cfg(test)]
impl TypeScope for NoOuterNames {
    fn binding_click_type(&self, _: &dyn crate::surface::binders::BinderKey) -> Option<ClickType> {
        None
    }
    fn algebraic_binding_click_type(
        &self,
        _: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        None
    }
    fn is_integer_binding(&self, _: &dyn crate::surface::binders::BinderKey) -> bool {
        false
    }
    fn binding_is_algebraic(&self, _: &dyn crate::surface::binders::BinderKey) -> bool {
        false
    }
    fn bound_array_element_type(
        &self,
        _: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        None
    }
    fn bound_pointer_pointee_type(
        &self,
        _: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        None
    }
    fn bound_enum_value_type(
        &self,
        _: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        None
    }
    fn binds_value(&self, _: &dyn crate::surface::binders::BinderKey) -> bool {
        false
    }
    fn program_binding_click_type(
        &self,
        _: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        None
    }
    fn bound_pointer_type(&self, _: &crate::kernel::BindingName) -> Option<ProgramType> {
        None
    }
    fn at_entry(&self, _: &PointInputs<'_>) -> Result<Box<dyn TypeScope + '_>, String> {
        Ok(Box::new(NoOuterNames))
    }
    fn at_point(
        &self,
        _: &ProgramPointSelector,
        _: &PointInputs<'_>,
    ) -> Result<Option<Box<dyn TypeScope + '_>>, String> {
        Ok(None)
    }
    fn call_result_point(&self) -> Option<&ProgramPointSelector> {
        None
    }
    fn contract_result_in_scope(&self) -> bool {
        false
    }
}

/// An imported match field can have a complete datatype even in a
/// resource fragment with no module definitions. Keep the declaration
/// in the same lexical entry as its type so shadowing clears both.
#[derive(Clone)]
struct BinderType {
    ty: ClickType,
    datatype: Option<AlgebraicType>,
}

pub(super) struct TypingEnvironment<'a> {
    outer: &'a dyn TypeScope,
    binders: PersistentBinderMap<BinderType>,
    /// The binders of the term being typed that lowering binds only to a
    /// value, such as a `let` of a native value whose type is not known
    /// here. Such a name is not unbound, though no type answers for it.
    value_binders: PersistentBinderMap<()>,
    /// The call `at(call, ..)` names inside the term being typed, in place
    /// of the outer scope's.
    call_result_point: Option<&'a ProgramPointSelector>,
}

impl<'a> TypingEnvironment<'a> {
    /// The typing environment of a lowering context, with no binders of its
    /// own.
    pub(super) fn of(outer: &'a SpecElaborationContext) -> Self {
        Self::in_scope(outer)
    }

    /// The typing environment of any outer scope, with no binders of its own.
    pub(super) fn in_scope(outer: &'a dyn TypeScope) -> Self {
        Self {
            outer,
            binders: PersistentBinderMap::default(),
            value_binders: PersistentBinderMap::default(),
            call_result_point: None,
        }
    }

    /// This environment's binders over `outer`, the scope at another point:
    /// a binder the clause declares stays in scope inside `old(..)` and
    /// `at(..)`, as lowering keeps its value there.
    pub(super) fn over<'b>(&self, outer: &'b dyn TypeScope) -> TypingEnvironment<'b>
    where
        'a: 'b,
    {
        TypingEnvironment {
            outer,
            binders: self.binders.clone(),
            value_binders: self.value_binders.clone(),
            call_result_point: self.call_result_point,
        }
    }

    /// This environment inside `at(selector, ..)`: `result` and region
    /// results name `selector`'s call.
    pub(super) fn at_call<'b>(&self, selector: &'b ProgramPointSelector) -> TypingEnvironment<'b>
    where
        'a: 'b,
    {
        TypingEnvironment {
            outer: self.outer,
            binders: self.binders.clone(),
            value_binders: self.value_binders.clone(),
            call_result_point: Some(selector),
        }
    }

    /// Bind `name` with the type its declaration gives it. Every typing
    /// query then answers for `name` from that type alone, as
    /// `check_declared_binder` checks lowering does too.
    pub(super) fn declare(
        &mut self,
        name: impl Into<crate::surface::binders::SurfaceBinder>,
        declared: ClickType,
    ) {
        self.binders.insert(
            name.into(),
            BinderType {
                ty: declared,
                datatype: None,
            },
        );
    }

    /// Type queries and the elaboration of a binder's body share the same
    /// lexical index. A value of unknown type still shadows the outer name.
    pub(super) fn with_local_type(&self, name: &SurfaceBinder, ty: Option<ClickType>) -> Self {
        match ty {
            Some(ty) => self.with_declared(name.clone(), ty),
            None => self.with_bound_value(name.clone()),
        }
    }

    /// This environment with `name` bound at `declared`, as a binder's body
    /// sees it.
    pub(super) fn with_declared(
        &self,
        name: impl Into<crate::surface::binders::SurfaceBinder>,
        declared: ClickType,
    ) -> Self {
        let mut inner = TypingEnvironment {
            outer: self.outer,
            binders: self.binders.clone(),
            value_binders: self.value_binders.clone(),
            call_result_point: self.call_result_point,
        };
        inner.declare(name, declared);
        inner
    }

    /// This environment with `name` bound to a value whose type is not
    /// known here, as the body of a `let` of such a value sees it.
    pub(super) fn with_bound_value(
        &self,
        name: impl Into<crate::surface::binders::SurfaceBinder>,
    ) -> Self {
        let mut inner = TypingEnvironment {
            outer: self.outer,
            binders: self.binders.clone(),
            value_binders: self.value_binders.clone(),
            call_result_point: self.call_result_point,
        };
        let name = name.into();
        inner.binders.remove(&name);
        inner.value_binders.insert(name, ());
        inner
    }

    /// The variant binds its fields in the scrutinee's own schema.
    pub(super) fn with_pattern(
        &self,
        datatype: &AlgebraicType,
        names: &[SurfaceBinder],
        fields: &[AlgebraicValueType],
    ) -> Self {
        let mut inner = TypingEnvironment {
            outer: self.outer,
            binders: self.binders.clone(),
            value_binders: self.value_binders.clone(),
            call_result_point: self.call_result_point,
        };
        for (name, field) in names.iter().zip(fields) {
            inner.binders.insert(
                name.clone(),
                BinderType {
                    ty: crate::surface::generics::click_type_from_algebraic_value_type(field),
                    datatype: match field {
                        AlgebraicValueType::Application(_) => datatype.resolve_nested_type(field),
                        _ => None,
                    },
                },
            );
        }
        inner
    }

    fn declared_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<&ClickType> {
        Some(&self.binders.get(name)?.ty)
    }

    pub(super) fn pattern_datatype(&self, term: &SyntaxTerm) -> Option<AlgebraicType> {
        let binder = if let Some(id) = term.generated_binder() {
            self.binders.get(&id)
        } else {
            match term {
                SyntaxTerm::Binding(name)
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => self.binders.get(name.as_str()),
                SyntaxTerm::AlgebraicVariable { name, .. } => self.binders.get(name),
                _ => None,
            }
        };
        binder?.datatype.clone()
    }

    /// Whether a binder of the term being typed declares `name`.
    pub(super) fn declares<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> bool {
        self.binders.get(name).is_some()
    }

    /// The type a name has here.
    pub(super) fn binding_click_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ClickType> {
        match self.declared_type(name) {
            Some(click_type) => Some(click_type.clone()),
            None if self.value_binders.get(name).is_some() => None,
            None => self.outer.binding_click_type(&name),
        }
    }

    /// The type of a name bound to an algebraic value: an algebraic binder's
    /// declared type, or an outer algebraic binding's.
    pub(super) fn algebraic_binding_click_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ClickType> {
        match self.declared_type(name) {
            Some(click_type @ ClickType::Algebraic(_)) => Some(click_type.clone()),
            Some(_) => None,
            None if self.value_binders.get(name).is_some() => None,
            None => self.outer.algebraic_binding_click_type(&name),
        }
    }

    /// Whether a name is bound to an Integer: an Integer binder, or an outer
    /// name lowering bound among the Integer bindings.
    pub(super) fn is_integer_binding<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> bool {
        match self.declared_type(name) {
            Some(click_type) => *click_type == ClickType::Integer,
            None if self.value_binders.get(name).is_some() => false,
            None => self.outer.is_integer_binding(&name),
        }
    }

    /// Whether a name is bound to an algebraic value.
    pub(super) fn binding_is_algebraic<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> bool {
        match self.declared_type(name) {
            Some(click_type) => matches!(click_type, ClickType::Algebraic(_)),
            None if self.value_binders.get(name).is_some() => false,
            None => self.outer.binding_is_algebraic(&name),
        }
    }

    /// The element type of a name bound to an array reference. A binder is
    /// never one: lowering drops the outer name's array reference when it
    /// binds the name.
    pub(super) fn bound_array_element_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        match self.declared_type(name) {
            Some(_) => None,
            None => self.outer.bound_array_element_type(&name),
        }
    }

    /// The pointee type of a name bound to a pointer: a pointer binder's
    /// declared pointee, or an outer name's lowered pointer's.
    pub(super) fn bound_pointer_pointee_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        match self.declared_type(name) {
            Some(click_type) => click_type
                .interface_type()
                .map(InterfaceType::to_kernel_type)
                .and_then(ProgramType::pointee_type),
            None => self.outer.bound_pointer_pointee_type(&name),
        }
    }

    /// The program type of a name bound to an enum or library value: a
    /// binder's declared type when it is one, or an outer name's lowered
    /// value's.
    pub(super) fn bound_enum_value_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        match self.declared_type(name) {
            Some(click_type) => click_type
                .interface_type()
                .map(InterfaceType::to_kernel_type)
                .filter(|ty| matches!(ty, ProgramType::Parameter(_))),
            None => self.outer.bound_enum_value_type(&name),
        }
    }

    /// Whether lowering binds the name to a value: a binder of the term
    /// being typed, or a name of the outer scope.
    pub(super) fn binds_value<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> bool {
        self.value_binders.get(name).is_some() || self.outer.binds_value(&name)
    }

    /// The outer scope at the function's entry, for `old(..)`. Only the
    /// outer scope moves: this environment's own binders, which only the
    /// binder check sets today, are not carried to the new point.
    pub(super) fn at_entry(
        &self,
        inputs: &PointInputs<'_>,
    ) -> Result<Box<dyn TypeScope + '_>, String> {
        self.outer.at_entry(inputs)
    }

    /// The outer scope at the recorded state `selector` names, for
    /// `at(selector, ..)`.
    pub(super) fn at_point(
        &self,
        selector: &ProgramPointSelector,
        inputs: &PointInputs<'_>,
    ) -> Result<Option<Box<dyn TypeScope + '_>>, String> {
        self.outer.at_point(selector, inputs)
    }

    /// The state the outer scope reads C names in.
    pub(super) fn read_point(&self) -> ReadPoint<'_> {
        self.outer.read_point()
    }

    pub(super) fn aggregate_local_type(&self, name: &str) -> Option<ProgramType> {
        self.outer.aggregate_local_type(name)
    }

    /// Whether `object` lives where this scope reads (`TypeScope::object_lives`).
    pub(super) fn object_lives(&self, object: &crate::kernel::BindingName) -> bool {
        self.outer.object_lives(object)
    }

    pub(super) fn call_result_point(&self) -> Option<&'a ProgramPointSelector> {
        self.call_result_point
            .or_else(|| self.outer.call_result_point())
    }

    /// A pointer binder steps by its declared referent.
    pub(super) fn bound_pointer_type(
        &self,
        name: &crate::kernel::BindingName,
    ) -> Option<ProgramType> {
        match self.declared_type(name) {
            Some(click_type) => click_type
                .interface_type()
                .map(InterfaceType::to_kernel_type)
                .filter(|ty| ty.is_thin_pointer()),
            None => self.outer.bound_pointer_type(name),
        }
    }

    /// Whether bare `result` names the contract's return value here.
    /// The declared type of the C local `name` at the recorded point the
    /// scope reads, unless a binder here hides the name.
    pub(super) fn point_local_type(&self, name: &str) -> Option<ProgramType> {
        if self.binders.get(name).is_some() {
            return None;
        }
        self.outer.point_local_type(name)
    }

    /// The element type of the C local array `name` at the recorded point
    /// the scope reads, unless a binder here hides the name.
    pub(super) fn point_local_array_element_type(&self, name: &str) -> Option<ProgramType> {
        if self.binders.get(name).is_some() {
            return None;
        }
        self.outer.point_local_array_element_type(name)
    }

    /// The pointer type of the C++ reference carrier `carrier` in the state
    /// the scope reads. A carrier is a program binding, outside the lexical
    /// binder namespace, so no binder here hides it.
    pub(super) fn point_reference_type(
        &self,
        carrier: &crate::kernel::BindingName,
    ) -> Option<ProgramType> {
        self.outer.point_reference_type(carrier)
    }

    /// The type the C++ reference carrier `carrier` points at in the state
    /// the scope reads.
    pub(super) fn point_reference_pointee(
        &self,
        carrier: &crate::kernel::BindingName,
    ) -> Option<ProgramType> {
        self.point_reference_type(carrier)
            .and_then(ProgramType::pointee_type)
    }

    /// The element type of the C string literal `identity` in the state the
    /// scope reads.
    pub(super) fn point_string_literal_element_type(
        &self,
        identity: &crate::kernel::StringLiteralId,
    ) -> Option<ProgramType> {
        self.outer.point_string_literal_element_type(identity)
    }

    pub(super) fn contract_result_in_scope(&self) -> bool {
        self.outer.contract_result_in_scope()
    }

    /// Whether the outer scope is closed to the function's C declarations.
    pub(super) fn hides_declarations(&self) -> bool {
        self.outer.hides_declarations()
    }

    /// The pointee of a proof local the outer scope binds to a pointer.
    pub(super) fn proof_local_pointee_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        match self.declared_type(name) {
            Some(_) => None,
            None => self.outer.proof_local_pointee_type(&name),
        }
    }

    /// The pointee of the contract result's value, where the outer scope
    /// binds it to a pointer.
    /// The type of the exception bare `exception` names here, unless the
    /// clause binds the spelling itself.
    pub(super) fn contract_exception_type(&self) -> Option<ProgramType> {
        if self.binders.get("exception").is_some() {
            return None;
        }
        self.outer.contract_exception_type()
    }

    pub(super) fn contract_result_pointee_type(&self) -> Option<ProgramType> {
        self.outer.contract_result_pointee_type()
    }

    /// `program::name` bypasses the lexical binders of this term.
    pub(super) fn qualified_program_type(&self, name: &str) -> Option<ClickType> {
        self.outer.program_binding_click_type(&name)
    }

    /// The type of a name read as a program binding. Lowering keeps an
    /// Integer binder in `integer_values` and an algebraic one in
    /// `algebraic_values`, and every other binder in `values`, which is all a
    /// program binding reads; a binder's type answers the same way.
    pub(super) fn program_binding_click_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ClickType> {
        match self.declared_type(name) {
            Some(ClickType::Integer | ClickType::Algebraic(_)) => None,
            Some(click_type) => Some(click_type.clone()),
            None if self.value_binders.get(name).is_some() => None,
            None => self.outer.program_binding_click_type(&name),
        }
    }
}

/// Check that a binder's declared type answers every typing query exactly as
/// the value lowering bound it to: the property that lets elaboration type a
/// binder from its declaration, before anything is lowered
/// (`design/typed-surface.md`). `lowered` is the context lowering built for
/// the binder's body.
#[cfg(test)]
pub(super) fn check_declared_binder(
    name: &SurfaceBinder,
    declared: &ClickType,
    lowered: &SpecElaborationContext,
) {
    let by_value = TypingEnvironment::of(lowered);
    let mut by_type = TypingEnvironment::of(lowered);
    by_type.declare(name, declared.clone());
    let binding_name = match name {
        SurfaceBinder::Written(written) => crate::kernel::BindingName::Named(written.clone()),
        SurfaceBinder::Generated(id) => crate::kernel::BindingName::Generated(*id),
    };
    let pairs: [(&str, String, String); 8] = [
        (
            "bound_pointer_type",
            format!("{:?}", by_type.bound_pointer_type(&binding_name)),
            format!("{:?}", by_value.bound_pointer_type(&binding_name)),
        ),
        (
            "binding_click_type",
            format!("{:?}", by_type.binding_click_type(name)),
            format!("{:?}", by_value.binding_click_type(name)),
        ),
        (
            "program_binding_click_type",
            format!("{:?}", by_type.program_binding_click_type(name)),
            format!("{:?}", by_value.program_binding_click_type(name)),
        ),
        (
            "algebraic_binding_click_type",
            format!("{:?}", by_type.algebraic_binding_click_type(name)),
            format!("{:?}", by_value.algebraic_binding_click_type(name)),
        ),
        (
            "binding_is_algebraic",
            format!("{:?}", by_type.binding_is_algebraic(name)),
            format!("{:?}", by_value.binding_is_algebraic(name)),
        ),
        (
            "bound_array_element_type",
            format!("{:?}", by_type.bound_array_element_type(name)),
            format!("{:?}", by_value.bound_array_element_type(name)),
        ),
        (
            "bound_pointer_pointee_type",
            format!("{:?}", by_type.bound_pointer_pointee_type(name)),
            format!("{:?}", by_value.bound_pointer_pointee_type(name)),
        ),
        (
            "bound_enum_value_type",
            format!("{:?}", by_type.bound_enum_value_type(name)),
            format!("{:?}", by_value.bound_enum_value_type(name)),
        ),
    ];
    for (query, typed, lowered) in pairs {
        assert_eq!(
            typed, lowered,
            "binder `{name:?}` declared `{declared:?}`: `{query}` answers differently from its lowered value"
        );
    }
}
