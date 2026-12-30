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
    let signatures = Signatures::index(
        imports
            .into_iter()
            .chain(std::iter::once(&*file))
            .flat_map(|module| {
                module.function_blocks().iter().chain(
                    module
                        .contract_definitions()
                        .iter()
                        .map(ContractDefinition::function_block),
                )
            }),
    );
    let mut definitions = Vec::with_capacity(uses.len());
    for (name, operation) in uses {
        instrumentation::record_deterministic_work(1);
        let block = signatures.get(&operation, &name)?;
        let body = conjunction(conditions(block).cloned());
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

/// Both named bindings and source-language selections query this index.
/// The answer contains exactly the value premises. Neither a postcondition
/// nor a proof, implementation or call site participates.
pub(in crate::surface) struct Signatures<'a>(BTreeMap<&'a str, Option<&'a FunctionBlock>>);

impl<'a> Signatures<'a> {
    pub(in crate::surface) fn index(blocks: impl Iterator<Item = &'a FunctionBlock>) -> Self {
        let mut signatures = BTreeMap::new();
        for block in blocks {
            instrumentation::record_deterministic_work(1);
            signatures
                .entry(block.signature().name())
                .and_modify(|entry| *entry = None)
                .or_insert(Some(block));
        }
        Self(signatures)
    }

    pub(in crate::surface) fn get(
        &self,
        operation: &str,
        member: &str,
    ) -> Result<&'a FunctionBlock, ClickError> {
        instrumentation::record_deterministic_work(1);
        self.0
            .get(operation)
            .ok_or_else(|| {
                declaration_error(format!(
                    "unknown contract `{operation}` in binding for `{member}`"
                ))
            })?
            .ok_or_else(|| {
                declaration_error(format!(
                    "ambiguous contract `{operation}` in binding for `{member}`"
                ))
            })
    }
}

pub(in crate::surface) fn conditions(
    block: &FunctionBlock,
) -> impl Iterator<Item = &SyntaxProposition> {
    block.requires().iter().filter_map(Requirement::proposition)
}

pub(in crate::surface) fn conjunction(
    conditions: impl Iterator<Item = SyntaxProposition>,
) -> SyntaxProposition {
    conditions
        .reduce(|left, right| SyntaxProposition::And(Box::new(left), Box::new(right)))
        .unwrap_or_else(|| bool_truth(bool_literal(true)))
}

/// A unary operation at a selected nominal type. Parameter substitution
/// uses the same binder-aware traversal as an ordinary predicate reveal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct Projection {
    pub member: String,
    pub receiver: String,
    pub body: Option<SyntaxProposition>,
}

impl Projection {
    pub(in crate::surface) fn at(
        &self,
        argument: &SyntaxTerm,
    ) -> Result<Option<SyntaxProposition>, String> {
        let Some(body) = &self.body else {
            return Ok(None);
        };
        instrumentation::record_deterministic_work(1);
        lowering::substitute_click_proposition(
            body,
            &BTreeMap::from([(self.receiver.clone(), argument.clone())]),
        )
        .map(Some)
    }

    pub(in crate::surface) fn apply(
        &self,
        arguments: &CallArguments,
    ) -> Result<SyntaxProposition, String> {
        let [argument] = &arguments[..] else {
            return Err("a consuming operation takes one receiver".into());
        };
        Ok(self
            .at(argument)?
            .unwrap_or_else(|| bool_truth(bool_literal(true))))
    }
}

pub(in crate::surface) type Projections = BTreeMap<String, Projection>;
