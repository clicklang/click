//! A predicate binding can name the value prerequisites of a program
//! operation. Publish one definition, at the instance's normal name, before
//! type checking. The permission to call the operation stays in its contract.
use super::*;

impl Catalog {
    pub(in crate::surface) fn bind_preconditions(
        &mut self,
        owner: &str,
        member: &str,
        ty: &ClickType,
        operation: String,
    ) -> String {
        let mut ty = ty.clone();
        generics::normalize_argument(&mut ty);
        let name = format!("{owner}::{member}::<{}>", generics::type_identity(&ty));
        self.preconditions.insert(name.clone(), operation);
        name
    }
}

pub(super) fn resolve(file: &mut ClickFile, imports: Option<&ClickFile>) -> Result<(), ClickError> {
    if file.bounds.preconditions.is_empty() {
        return Ok(());
    }
    let uses = std::mem::take(&mut std::sync::Arc::make_mut(&mut file.bounds).preconditions);
    let mut signatures = BTreeMap::new();
    for module in imports.into_iter().chain(std::iter::once(&*file)) {
        let contracts = module
            .contract_definitions()
            .iter()
            .map(ContractDefinition::function_block);
        for block in module.function_blocks().iter().chain(contracts) {
            instrumentation::record_deterministic_work(1);
            signatures
                .entry(block.signature().name())
                .and_modify(|entry| *entry = None)
                .or_insert(Some(block));
        }
    }
    let mut definitions = Vec::with_capacity(uses.len());
    for (name, operation) in uses {
        instrumentation::record_deterministic_work(1);
        let block = signatures
            .get(operation.as_str())
            .ok_or_else(|| {
                declaration_error(format!(
                    "unknown contract `{operation}` in binding for `{name}`"
                ))
            })?
            .ok_or_else(|| {
                declaration_error(format!(
                    "ambiguous contract `{operation}` in binding for `{name}`"
                ))
            })?;
        // Neither postconditions nor a proof, implementation or call site
        // participate. A resource can never be obtained by revealing a fact.
        let body = block
            .requires()
            .iter()
            .filter_map(|requirement| match requirement {
                Requirement::Proposition(proposition) => Some(proposition.clone()),
                Requirement::Resource(_) | Requirement::LoadableSegment { .. } => None,
            })
            .reduce(|left, right| SyntaxProposition::And(Box::new(left), Box::new(right)))
            .unwrap_or_else(|| bool_truth(bool_literal(true)));
        definitions.push(PredicateDefinition {
            name,
            type_bounds: TypeBounds::new(),
            type_parameters: Vec::new(),
            parameters: block.signature().parameters().to_vec(),
            body: Some(body),
        });
    }
    file.predicate_definitions.extend(definitions);
    Ok(())
}
