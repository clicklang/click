//! The scope an inlined predicate's body is written in: only the
//! predicate's parameters, at the types its definition declares, as lowering
//! binds nothing else when it lowers the body (`design/typed-surface.md`).

use super::*;
use typing_environment::{PointInputs, TypeScope};

#[derive(Clone, Copy)]
pub(super) struct PredicateScope<'a> {
    pub(super) parameters: &'a [FunctionParameter],
}

impl PredicateScope<'_> {
    /// The parameter `name` spells, if any.
    fn parameter(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<&FunctionParameter> {
        let crate::surface::binders::BinderKeyRef::Written(spelling) = name.binder_key()? else {
            return None;
        };
        self.parameters
            .iter()
            .find(|parameter| parameter.name() == spelling)
    }

    /// A parameter bound to a value, rather than to an array reference or
    /// an algebraic value.
    fn value_parameter(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<&FunctionParameter> {
        self.parameter(name).filter(|parameter| {
            matches!(
                parameter.click_type(),
                ClickType::Program(_) | ClickType::CObjectPointer { .. }
            ) && !crate::surface::parameter_is_click_array_ref(parameter)
        })
    }
}

impl TypeScope for PredicateScope<'_> {
    fn binding_click_type(
        &self,
        name: &dyn crate::surface::binders::BinderKey,
    ) -> Option<ClickType> {
        self.algebraic_binding_click_type(name)
            .or_else(|| self.program_binding_click_type(name))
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
    fn is_integer_binding(&self, _: &dyn crate::surface::binders::BinderKey) -> bool {
        false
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
        crate::surface::click_array_element_type(parameter.interface_type())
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
            .filter(|click_type| {
                matches!(
                    click_type,
                    ClickType::Program(_) | ClickType::CObjectPointer { .. }
                )
            })
            .cloned()
    }
    fn bound_pointer_element(&self, name: &crate::kernel::BindingName) -> Option<PointerElement> {
        let parameter = self.value_parameter(&name.named()?.to_string())?;
        match parameter.click_type() {
            ClickType::CObjectPointer { struct_name, .. } => {
                Some(PointerElement::Struct(struct_name.clone()))
            }
            ClickType::Program(interface_type) => {
                let ty = interface_type.to_kernel_type();
                ty.is_pointer()
                    .then(|| PointerElement::Pointee(ty.pointee_type()))
            }
            _ => None,
        }
    }
    /// The body binds no state of its own: a name read at another point is
    /// not one of its parameters.
    fn at_entry(&self, _: &PointInputs<'_>) -> Result<Box<dyn TypeScope + '_>, String> {
        Ok(Box::new(PredicateScope { parameters: &[] }))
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
