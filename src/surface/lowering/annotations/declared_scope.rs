//! The scope a proof clause is written in, read from declarations alone: the
//! Click names the proof binds, at the types they were bound with, and the C
//! names in scope at the clause's position, at their declared types. Unlike a
//! lowering context, it holds no C value, so a proof driver can elaborate a
//! clause against it before lowering (`design/typed-surface.md`).

use super::*;
use declarations::{Declarations, ReadPoint};
use typing_environment::{PointInputs, TypeScope};

#[derive(Clone)]
pub(super) struct DeclaredScope<'a> {
    pub(super) declarations: &'a Declarations<'a>,
    pub(super) integer_values: &'a PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    pub(super) algebraic_values: &'a PersistentBinderMap<SpecAlgebraicExpression>,
    /// A standalone proof has just its captured locals. While elaborating
    /// a lowered context, its lexical references carry their types too.
    pub(super) values: &'a PersistentBinderMap<SpecBinding>,
    /// The proof locals bound to captured machine values: Click names, typed
    /// by their values, that shadow the C names and theorem parameters
    /// declared here.
    pub(super) proof_local_values: &'a PersistentBinderMap<SpecExpression>,
    /// Whether bare `result` names the function's return value here.
    pub(super) contract_result_in_scope: bool,
    /// The type of the exception bare `exception` names here.
    pub(super) contract_exception_type: Option<ProgramType>,
    /// The function execution's recorded states, where there is one.
    pub(super) retained_states: Option<&'a RecordedStates>,
    /// The program point an enclosing `at` reads, whose recorded state
    /// declares its locals.
    pub(super) point: Option<ProgramPointSelector>,
    /// Whether an enclosing `old` reads the function's entry instead.
    pub(super) entry: bool,
    /// The state the clause's current names are read in, where the proof
    /// that states it has one: an execution proof's frontier state.
    pub(super) current_state: Option<&'a ExecutionState>,
}

impl<'a> DeclaredScope<'a> {
    /// The scope a clause lowered in `context` is written in: `declarations`
    /// for its C names, and the Click names the context binds.
    pub(super) fn of_context(
        declarations: &'a Declarations<'a>,
        context: &'a SpecElaborationContext,
        retained_states: Option<&'a RecordedStates>,
    ) -> Self {
        Self {
            declarations,
            integer_values: &context.integer_values,
            algebraic_values: &context.algebraic_values,
            values: &context.values,
            proof_local_values: &context.proof_local_values,
            contract_result_in_scope: context.contract_result_in_scope,
            contract_exception_type: TypeScope::contract_exception_type(context),
            retained_states,
            point: None,
            entry: false,
            current_state: None,
        }
    }
}

impl DeclaredScope<'_> {
    /// The state the names this scope reads are declared in: the state its
    /// proof recorded at the point an enclosing `at` reads, or outside any
    /// `at` the proof's current state.
    fn point_state(&self) -> Option<&ExecutionState> {
        match self.read_point() {
            ReadPoint::Current(state) | ReadPoint::Recorded(state) | ReadPoint::Entry(state) => {
                state
            }
        }
    }

    /// The statement region the point this scope reads stands at.
    fn point_region(&self) -> Option<usize> {
        match self.point.as_ref()? {
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: crate::surface::CodeRegionRef::Region(region),
                ..
            }) => Some(*region),
            _ => None,
        }
    }

    /// The C declaration `name` spells here, resolved through the bindings
    /// in scope, unless the proof binds the spelling itself.
    fn c_name(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<crate::kernel::BindingName> {
        let crate::surface::binders::BinderKeyRef::Written(spelling) = name.binder_key()? else {
            return None;
        };
        if self.integer_values.contains_key(spelling)
            || self.algebraic_values.contains_key(spelling)
        {
            return None;
        }
        self.program_name(name)
    }

    /// The C declaration `name` spells here as a program binding reads it,
    /// even where a Click Integer or algebraic binder has the same spelling:
    /// `program::iterations` inside a loop whose pass count is `iterations`.
    /// The lowering context answers a program binding from `values` alone,
    /// where no such binder is kept.
    fn program_name(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<crate::kernel::BindingName> {
        let crate::surface::binders::BinderKeyRef::Written(spelling) = name.binder_key()? else {
            return None;
        };
        Some(
            self.declarations
                .source_binding(spelling.into(), self.read_point()),
        )
    }

    /// The declared C type of `name`, as written: an array keeps its array
    /// type.
    fn declared_type(&self, name: &dyn crate::surface::binders::BinderKey) -> Option<ProgramType> {
        let resolved = self.c_name(name)?;
        self.declarations
            .c_variable_type(resolved.clone(), self.read_point())
            .or_else(|| self.point_local_type(resolved.named()?))
    }
}

impl TypeScope for DeclaredScope<'_> {
    fn proof_local_pointee_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        super::bound_value_pointee_type(self.proof_local_values.get(name)?)
    }
    fn binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        if self.integer_values.contains_key(name) {
            return Some(ClickType::Integer);
        }
        if let Some(click_type) = self.algebraic_binding_click_type(name) {
            return Some(click_type);
        }
        self.program_binding_click_type(name)
    }
    fn algebraic_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        self.algebraic_values.get(name).map(|value| {
            generics::click_type_from_algebraic_value_type(&value.algebraic_type.value_type())
        })
    }
    fn is_integer_binding(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.integer_values.contains_key(name)
    }
    fn binding_is_algebraic(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.algebraic_values.contains_key(name)
    }
    fn bound_array_element_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        if self.proof_local_values.contains_key(name) {
            return None;
        }
        self.declared_type(name)?.array_element_type()
    }
    fn bound_pointer_pointee_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        if let Some(value) = self.proof_local_values.get(name) {
            return super::bound_value_pointee_type(value);
        }
        if let Some(value) = self.values.get(name)
            && (matches!(value, SpecBinding::Variable(_))
                || matches!(
                    name.binder_key(),
                    Some(crate::surface::binders::BinderKeyRef::Generated(_))
                ))
        {
            return value.pointee_type();
        }
        self.declared_type(name)
            .filter(|ty| ty.is_thin_pointer())?
            .pointee_type()
    }
    fn bound_enum_value_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        if let Some(value) = self.proof_local_values.get(name) {
            return match value {
                SpecExpression::Value(value)
                    if matches!(value.program_type(), ProgramType::Parameter(_)) =>
                {
                    Some(value.program_type())
                }
                _ => None,
            };
        }
        self.declared_type(name)
            .filter(|ty| matches!(ty, ProgramType::Parameter(_)))
            .or_else(|| match self.values.get(name)? {
                SpecBinding::Expression(SpecExpression::Value(value))
                    if matches!(value.program_type(), ProgramType::Parameter(_)) =>
                {
                    Some(value.program_type())
                }
                _ => None,
            })
    }
    fn binds_value(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.values.contains_key(name) || self.proof_local_values.contains_key(name)
    }
    fn program_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        if let Some(value) = self.proof_local_values.get(name) {
            return spec_expression_click_type(value);
        }
        // A theorem's native parameter has the type the theorem declares.
        if let Some(SpecBinding::Variable(ty)) = self.values.get(name) {
            return ty.map(ClickType::Program);
        }
        if let Some(crate::surface::binders::BinderKeyRef::Written(spelling)) = name.binder_key()
            && let Some(declared) = self.declarations.click_parameter_types.get(spelling)
        {
            return Some(declared.clone());
        }
        let resolved = self.program_name(name)?;
        // As a C name is read: declared where the clause is written, or a
        // local of the recorded state an enclosing `at` reads.
        let Some(declared) = self
            .declarations
            .c_variable_type(resolved.clone(), self.read_point())
            .or_else(|| self.point_local_type(resolved.named()?))
        else {
            // A Click binder with no C declaration, such as the index of a
            // range fold lowered from its Syntax form, has the type its
            // value carries, as a generated binder does.
            return match resolved.named() {
                Some(spelling)
                    if !self
                        .declarations
                        .declares_c_object(spelling, self.read_point()) =>
                {
                    self.values.get(name)?.click_type()
                }
                _ => None,
            };
        };
        let ty = match declared {
            ProgramType::Array(element, _) => element.get().ptr(),
            ProgramType::Struct(_) if resolved.local_id().is_some_and(|id| id.is_parameter()) => {
                declared.ptr()
            }
            ProgramType::Struct(_) => return None,
            _ => declared,
        };
        Some(ClickType::Program(InterfaceType::from(ty)))
    }
    fn bound_pointer_type(&self, name: &crate::kernel::BindingName) -> Option<ProgramType> {
        if let Some(SpecExpression::Value(value)) = name.named_in(self.proof_local_values) {
            return value
                .value()
                .pointer()
                .map(|pointer| pointer.program_type());
        }
        let name = self
            .declarations
            .source_binding(name.clone(), self.read_point());
        // A name with no C declaration of its own steps as its value does:
        // a theorem's parameter by the pointer it is bound to, and a
        // parameter or `result` a function's contract spells by what the
        // function declares, its struct or its declared type's pointee.
        binding_pointer_type(
            &name,
            || {
                self.declarations
                    .c_variable_type(name.clone(), self.read_point())
            },
            || {
                if let Some(pointer) = name
                    .metadata_name()
                    .and_then(|name| self.declarations.entry_values.get_retained(name))
                    .and_then(|value| value.value().pointer())
                {
                    return Some(pointer.program_type());
                }
                let ty = self
                    .declarations
                    .c_variable_type(name.clone(), self.read_point())
                    .filter(|ty| ty.is_thin_pointer())?;
                Some(ty)
            },
        )
    }
    /// In the state this scope reads, the object lives where that state
    /// binds it. With none, a postcondition outside any `at` is read at the
    /// function's exit, where no call's copy lives.
    fn aggregate_local_type(&self, name: &str) -> Option<ProgramType> {
        Some(
            self.point_state()?
                .locals()
                .aggregate_layout(name)?
                .program_type(),
        )
    }
    fn object_lives(&self, object: &crate::kernel::BindingName) -> bool {
        match self.point_state() {
            Some(state) => state.locals().binds(object.clone()),
            None => self.point.is_some() || !self.contract_result_in_scope,
        }
    }
    fn at_entry(&self, _: &PointInputs<'_>) -> Result<Box<dyn TypeScope + '_>, String> {
        Ok(Box::new(DeclaredScope {
            entry: true,
            ..self.clone()
        }))
    }
    fn at_point(
        &self,
        selector: &ProgramPointSelector,
        _: &PointInputs<'_>,
    ) -> Result<Option<Box<dyn TypeScope + '_>>, String> {
        Ok(Some(Box::new(DeclaredScope {
            point: Some(selector.clone()),
            entry: false,
            ..self.clone()
        })))
    }
    /// A local of the state an enclosing `at` reads: an object local's
    /// declared type, or the type of the value a held-value local keeps in
    /// memory, as the lowering context's point environment binds it. One
    /// name has one binding, so at most one of the two answers.
    fn point_local_type(&self, name: &str) -> Option<ProgramType> {
        if let Some(ty) = self.point_state().and_then(|state| {
            state
                .local_object_type(name)
                .or_else(|| state.locals().held_value_local(name).map(|(ty, _)| ty))
                .or_else(|| state.locals().get(name).map(|value| value.program_type()))
        }) {
            return Some(ty);
        }
        // With no state recorded there, a statement point's locals are the
        // declarations the front end recorded in scope throughout it.
        self.declarations
            .statement_declarations
            .as_ref()?
            .local_type(self.point_region()?, name)
    }
    fn point_string_literal_element_type(
        &self,
        identity: &crate::kernel::StringLiteralId,
    ) -> Option<ProgramType> {
        // A literal is the same in every state of the function, so where no
        // state is recorded at the point, the current state holds it.
        self.point_state()
            .or(self.current_state)?
            .literal_values
            .get(identity)?
            .program_type()
            .pointee_type()
    }
    fn point_reference_type(&self, carrier: &crate::kernel::BindingName) -> Option<ProgramType> {
        self.point_state()
            .or(self.current_state)?
            .locals()
            .get(carrier)
            .map(|value| value.program_type())
    }
    fn point_local_array_element_type(&self, name: &str) -> Option<ProgramType> {
        if let Some(ty) = self
            .point_state()
            .and_then(|state| state.global_array_element_type(name))
        {
            return Some(ty);
        }
        self.declarations
            .statement_declarations
            .as_ref()?
            .local_type(self.point_region()?, name)?
            .array_element_type()
    }
    /// Inside `at(selector, ..)` a call result is the one recorded at
    /// `selector`, as the lowering context's point environment reads it.
    fn call_result_point(&self) -> Option<&ProgramPointSelector> {
        self.point.as_ref()
    }
    fn read_point(&self) -> ReadPoint<'_> {
        match self.point.as_ref() {
            _ if self.entry => ReadPoint::Entry(None),
            Some(point) => {
                let recorded = self.retained_states.and_then(|states| states.get(point));
                match point {
                    ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: crate::surface::CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }) => ReadPoint::Entry(recorded),
                    _ => ReadPoint::Recorded(recorded),
                }
            }
            None => ReadPoint::Current(self.current_state),
        }
    }
    fn contract_result_in_scope(&self) -> bool {
        self.contract_result_in_scope
    }
    fn contract_exception_type(&self) -> Option<ProgramType> {
        self.contract_exception_type
    }
}
