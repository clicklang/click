//! The scope an inlined predicate's body is written in: only the
//! predicate's parameters, at the types its definition declares, as lowering
//! binds nothing else when it lowers the body (`design/typed-surface.md`).

use super::*;
use typing_environment::{PointInputs, TypeScope};

#[derive(Default)]
pub(super) struct PredicateScope<'a> {
    parameters: BTreeMap<&'a str, &'a FunctionParameter>,
}

impl<'a> PredicateScope<'a> {
    pub(super) fn new(parameters: &'a [FunctionParameter]) -> Self {
        crate::instrumentation::record_deterministic_work(parameters.len());
        Self {
            parameters: parameters.iter().map(|p| (p.name(), p)).collect(),
        }
    }

    /// The parameter `name` spells, if any.
    fn parameter(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<&FunctionParameter> {
        let crate::surface::binders::BinderKeyRef::Written(spelling) = name.binder_key()? else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        self.parameters.get(spelling).copied()
    }

    /// A parameter bound to a value, rather than to an array reference or
    /// an algebraic value.
    fn value_parameter(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<&FunctionParameter> {
        self.parameter(name).filter(|parameter| {
            matches!(parameter.click_type(), ClickType::Program(_))
                && !crate::surface::parameter_is_click_array_ref(parameter)
        })
    }
}

impl TypeScope for PredicateScope<'_> {
    fn binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        self.parameter(name).map(|p| p.click_type().clone())
    }
    fn algebraic_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        self.parameter(name)
            .map(FunctionParameter::click_type)
            .filter(|click_type| matches!(click_type, ClickType::Algebraic(_)))
            .cloned()
    }
    fn is_integer_binding(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.parameter(name)
            .is_some_and(|p| p.click_type() == &ClickType::Integer)
    }
    fn binding_is_algebraic(&self, name: &dyn crate::surface::binders::BinderKey) -> bool {
        self.algebraic_binding_click_type(name).is_some()
    }
    fn bound_array_element_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        let parameter = self
            .parameter(name)
            .filter(|parameter| crate::surface::parameter_is_click_array_ref(parameter))?;
        parameter.interface_type().to_kernel_type().subscript_type()
    }
    fn bound_pointer_pointee_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        self.value_parameter(name)?
            .interface_type()
            .to_kernel_type()
            .pointee_type()
    }
    fn bound_enum_value_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ProgramType> {
        let ty = self
            .value_parameter(name)?
            .interface_type()
            .to_kernel_type();
        matches!(ty, ProgramType::Parameter(_)).then_some(ty)
    }
    fn binds_value(&self, _: &dyn crate::surface::binders::BinderKey) -> bool {
        false
    }
    /// A C parameter, an array reference's included: a bare read of an
    /// array parameter is its pointer.
    fn program_binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        self.parameter(name)
            .map(FunctionParameter::click_type)
            .filter(|click_type| matches!(click_type, ClickType::Program(_)))
            .cloned()
    }
    fn bound_pointer_type(&self, name: &crate::kernel::BindingName) -> Option<ProgramType> {
        let parameter = self.value_parameter(&name.named()?.to_string())?;
        match parameter.click_type() {
            ClickType::Program(interface_type) => {
                let ty = interface_type.to_kernel_type();
                ty.is_thin_pointer().then_some(ty)
            }
            _ => None,
        }
    }
    /// The body binds no state of its own: a name read at another point is
    /// not one of its parameters.
    fn at_entry(&self, _: &PointInputs<'_>) -> Result<Box<dyn TypeScope + '_>, String> {
        Ok(Box::new(PredicateScope::default()))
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
    fn hides_declarations(&self) -> bool {
        true
    }
}
