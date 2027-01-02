//! Pull in the library declarations named only by a program contract.
//! An opaque import has no call site at which Charon could discover them.
use super::{
    super::{
        LoanCall, LoanDeclarations, LoanInput, LoanTarget, charon,
        schema::{Function, Type},
    },
    *,
};
use crate::instrumentation::record_deterministic_work as work;
use std::collections::BTreeMap;

/// Binder positions for the resource clauses of a closing contract.
/// Resolve only operations registered in the bundled effect catalog.
#[derive(Clone, Copy, Debug)]
pub struct LoanProtocol {
    pub operation: &'static str,
    pub receiver: &'static str,
    pub library: &'static str,
    pub parameters: &'static [String],
    pub saved: usize,
    pub with_result: bool,
    pub mutable: bool,
    pub inherited: bool,
}

/// Called once when indexing the bundled contracts. An item detached
/// from a cursor cannot be described by just the cursor's receiver.
pub fn loan_protocols() -> impl Iterator<Item = LoanProtocol> {
    CATALOG.loans.iter().filter_map(|(&operation, loan)| {
        if CATALOG.nested.contains(operation)
            || matches!(loan.backing, Backing::Detached | Backing::DetachedMut)
        {
            return None;
        }
        let mut name = names::qualified_name(operation.split("::"));
        let receiver = CATALOG.declaration(&name)?.receiver()?;
        names::push_path_segment(&mut name, "on_expiry");
        let close = CATALOG.declaration(&name)?;
        Some(LoanProtocol {
            operation,
            receiver,
            library: close.file,
            parameters: &close.parameters,
            saved: loan.saved,
            with_result: loan.with_result,
            mutable: loan.backing != Backing::Shared,
            inherited: loan.backing == Backing::Inherited,
        })
    })
}

impl LoanCall {
    pub(in crate::languages::rust) fn element<'a>(
        &self,
        function: &'a Function,
    ) -> Option<&'a Type> {
        let LoanInput::Parameter(i) = self.inputs.first()? else {
            return None;
        };
        match &function.parameters.get(*i)?.value_type {
            Type::Reference { pointee, .. } => match pointee.as_ref() {
                Type::Collection { element, .. } => Some(element),
                _ => None,
            },
            Type::Borrowed { element, .. } => Some(element),
            _ => None,
        }
    }

    pub(in crate::languages::rust) fn instance(&self, element: &Type) -> Option<String> {
        let mut name = names::qualified_name(self.operation.split("::"));
        names::push_type_argument(&mut name, &element.resource_type_name()?);
        Some(name)
    }

    fn declaration(
        &self,
        name: &str,
        element: &Type,
        span: &super::super::schema::Span,
        enums: &mut charon::EnumInstances,
    ) -> Option<Function> {
        CATALOG.loans.get(self.operation.as_str())?;
        let generic = names::qualified_name(self.operation.split("::"));
        let (parameters, result) = CATALOG
            .declaration(&generic)?
            .opening_signature(element, enums)?;
        Some(charon::generic_declaration(
            name,
            result,
            parameters,
            self.operation.clone(),
            span.clone(),
        ))
    }
}

pub(in crate::languages::rust) fn link_openings(
    functions: &[Function],
    declarations: &LoanDeclarations,
    methods: &mut BTreeMap<String, Function>,
    enums: &mut charon::EnumInstances,
) -> Result<(), String> {
    if declarations.is_empty() {
        return Ok(());
    }
    for f in functions {
        work(1);
        let Some(Some(loans)) = declarations.get(&f.name) else {
            continue;
        };
        for opening in loans.members() {
            let invalid = || {
                format!(
                    "invalid returned loan in `{}` from `{}`",
                    names::display_rust_names(&f.name),
                    opening.call.operation
                )
            };
            let element = opening.call.element(f).ok_or_else(invalid)?;
            let mut pending = Vec::new();
            let children = match &opening.target {
                LoanTarget::Product(parts) => parts.as_slice(),
                _ => &[],
            };
            for call in std::iter::once(&opening.call)
                .chain(children.iter().filter_map(|part| part.child.as_ref()))
            {
                let name = call.instance(element).ok_or_else(invalid)?;
                if let std::collections::btree_map::Entry::Vacant(slot) = methods.entry(name) {
                    let method = call
                        .declaration(slot.key(), element, &f.span, enums)
                        .ok_or_else(invalid)?;
                    slot.insert(method);
                }
                pending.extend(call.inputs.iter());
            }
            while let Some(input) = pending.pop() {
                work(1);
                match input {
                    LoanInput::Parameter(i) => {
                        f.parameters.get(*i).ok_or_else(invalid)?;
                    }
                    LoanInput::Observed { receiver, observer } => {
                        let param = f.parameters.get(*receiver).ok_or_else(invalid)?;
                        let instance = observer.instance(&param.value_type).ok_or_else(invalid)?;
                        methods
                            .entry(instance)
                            .or_insert_with_key(|instance| observer.declaration(instance, param));
                    }
                    LoanInput::Computed(expr) => pending.extend([&expr.left, &expr.right]),
                    LoanInput::Usize(_) => {}
                }
            }
        }
    }
    Ok(())
}
