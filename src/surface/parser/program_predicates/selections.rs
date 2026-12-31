//! A program application keeps the nominal selection made by the source
//! adapter until the ordinary parser has produced all its contracts. Form
//! these unary predicates in dependency order, once per selected receiver.
use super::*;
use crate::surface::bounds::preconditions::{
    Projection, Projections, Signatures, conditions, conjunction,
};
use crate::surface::validation::AnalysisInput;

#[derive(Clone, Debug, Default)]
pub(in crate::surface::parser) struct Selections {
    /// The ordinary predicate declaration. Node IDs are private selection
    /// keys, never a source of names or type information.
    pub member: String,
    pub nodes: BTreeMap<String, Selection>,
}

#[derive(Clone, Debug)]
pub(in crate::surface::parser) struct Variant {
    pub name: String,
    pub fields: Vec<Option<String>>,
}

#[derive(Clone, Debug)]
pub(in crate::surface::parser) enum Selection {
    Trivial,
    Parameter(String),
    Contract {
        operation: String,
        receiver: String,
        resource: String,
    },
    Fields {
        record: String,
        fields: Vec<(String, String)>,
    },
    Cases {
        datatype: String,
        variants: Vec<Variant>,
    },
    Cell(String),
}

impl Selection {
    pub(in crate::surface::parser) fn children(&self) -> Vec<&str> {
        match self {
            Self::Fields { fields, .. } => fields.iter().map(|(_, id)| id.as_str()).collect(),
            Self::Cases { variants, .. } => variants
                .iter()
                .flat_map(|v| v.fields.iter().flatten().map(String::as_str))
                .collect(),
            Self::Cell(cell) => vec![cell.as_str()],
            _ => Vec::new(),
        }
    }
}

impl Selections {
    pub(in crate::surface::parser) fn bind(
        &self,
        parser: &Parser,
        blocks: &[FunctionBlock],
    ) -> Result<Projections, ClickError> {
        if self.nodes.is_empty() {
            return Ok(Projections::new());
        }
        let signatures = Signatures::index(blocks.iter());
        let mut waiting = BTreeMap::new();
        let mut users = BTreeMap::<&str, Vec<&str>>::new();
        let mut ready = Vec::new();
        let mut operations = BTreeMap::new();
        for (id, node) in &self.nodes {
            let mut inputs = node.children();
            if let Selection::Contract {
                operation,
                receiver,
                resource,
            } = node
            {
                let block = signatures.get(operation, &self.member)?;
                check_receiver(block, receiver, resource)
                    .map_err(|error| error.at_declaration(operation))?;
                operations.insert(id.as_str(), block);
                let mut pending = conditions(block)
                    .map(AnalysisInput::Proposition)
                    .collect::<Vec<_>>();
                while let Some(item) = pending.pop() {
                    work(1);
                    if let AnalysisInput::Term(SyntaxTerm::Call { name, .. })
                    | AnalysisInput::Proposition(SyntaxProposition::PredicateCall {
                        name, ..
                    }) = item
                        && self.nodes.contains_key(name)
                    {
                        inputs.push(name);
                    }
                    item.for_each_child(|child| pending.push(child));
                }
            }
            if inputs.is_empty() {
                ready.push(id.as_str());
            } else {
                waiting.insert(id.as_str(), inputs.len());
            }
            for child in inputs {
                users.entry(child).or_default().push(id);
            }
        }
        let mut compiled = Projections::new();
        while let Some(id) = ready.pop() {
            work(1);
            let block = operations.get(id).copied();
            let projection = self.nodes[id]
                .compile(parser, &self.member, block, &compiled)
                .map_err(|error| match block {
                    Some(block) => error.at_declaration(block.signature().name()),
                    None => error,
                })?;
            compiled.insert(id.into(), projection);
            for &parent in users.get(id).into_iter().flatten() {
                let remaining = waiting.get_mut(parent).unwrap();
                *remaining -= 1;
                if *remaining == 0 {
                    waiting.remove(parent);
                    ready.push(parent);
                }
            }
        }
        if !waiting.is_empty() {
            let mut error = ClickError::new(format!("recursive {} precondition", self.member));
            if let Some(block) = waiting.keys().find_map(|id| operations.get(id)) {
                error = error.at_declaration(block.signature().name());
            }
            return Err(error);
        }
        Ok(compiled)
    }
}

// A consuming method may use the type resource transferred with its
// receiver. A projection cannot provide memory or a second permission.
fn check_receiver(block: &FunctionBlock, receiver: &str, resource: &str) -> Result<(), ClickError> {
    let invalid = || {
        ClickError::new(format!(
            "consuming cleanup in `{}` requires a by-value receiver with only value preconditions and its own type resource; extra memory needs an explicit contract",
            block.signature().name()
        ))
    };
    if !matches!(block.signature().parameters(), [p] if p.name() == receiver)
        || !block.iterated_views.is_empty()
    {
        return Err(invalid());
    }
    let mut transferred = false;
    for requirement in block.requires() {
        work(1);
        match requirement {
            Requirement::Proposition(_) => {}
            Requirement::Resource(clause)
                if !transferred
                    && let ResourceClause::Declared {
                        access: ResourceAccessMode::Own,
                        name,
                        arguments,
                        ..
                    } = clause.without_name()
                    && name == resource
                    && matches!(arguments.as_slice(),
                    [SyntaxTerm::ProgramExpression(ProgramExpression::Variable(crate::kernel::BindingName::Named(x)))] if x == receiver) =>
            {
                transferred = true
            }
            _ => return Err(invalid()),
        }
    }
    Ok(())
}

/// An empty child contributes no guard, even under a collection's range
/// restriction. Inspect the original application so this cannot discard
/// an unrelated source condition that happens to end in `true`.
fn empty_projection(mut condition: &SyntaxProposition, compiled: &Projections) -> bool {
    if matches!(condition, SyntaxProposition::Value(v) if bool_literal_value(v) == Some(true))
        || matches!(condition, SyntaxProposition::Comparison { left, operator: ComparisonOperator::Equal, right }
            if bool_literal_value(left) == Some(true) && bool_literal_value(right) == Some(true))
    {
        return true;
    }
    while let SyntaxProposition::ForAll { body, .. } | SyntaxProposition::Implies(_, body) =
        condition
    {
        condition = body;
    }
    matches!(condition, SyntaxProposition::PredicateCall { name, .. }
        if compiled.get(name).is_some_and(|child| child.body.is_none()))
}

impl Selection {
    fn compile(
        &self,
        parser: &Parser,
        member: &str,
        block: Option<&FunctionBlock>,
        compiled: &Projections,
    ) -> Result<Projection, ClickError> {
        let mut receiver = String::from("#receiver");
        let mut parts = Vec::new();
        let variable =
            ProgramExpression::Variable(crate::kernel::BindingName::Named(receiver.clone()));
        let value = SyntaxTerm::ProgramExpression(variable.clone());
        match self {
            Self::Trivial => {}
            Self::Contract {
                receiver: parameter,
                ..
            } => {
                receiver.clone_from(parameter);
                let bindings = lowering::ContractSubstitutions::for_projections(compiled);
                for condition in conditions(block.expect("indexed contract")) {
                    let body = lowering::substitute_click_proposition_in(condition, &bindings)
                        .map_err(ClickError::new)?;
                    if !empty_projection(condition, compiled) {
                        parts.push(body);
                    }
                }
            }
            Self::Parameter(parameter) => {
                let argument = ClickType::Program(InterfaceType::Parameter(
                    crate::kernel::TypeParameterName::intern(parameter),
                ));
                parts.push(SyntaxProposition::PredicateCall {
                    name: member.into(),
                    arguments: CallArguments::typed(Box::new([argument]), vec![value]),
                });
            }
            Self::Cell(id) => {
                let load =
                    lowering::contract_c_unary(value, ProgramExpression::Load(Box::new(variable)));
                parts.extend(compiled[id].at(&load).map_err(ClickError::new)?);
            }
            Self::Fields { record, fields } => {
                for (name, id) in fields {
                    if compiled[id].body.is_none() {
                        continue;
                    }
                    let field =
                        parser.resolve_struct_field_metadata(record, name, FieldUse::Load)?;
                    let pointer = parser.member_field_pointer(variable.clone(), &field);
                    let argument = SyntaxTerm::Field {
                        base: Box::new(value.clone()),
                        field: name.clone(),
                        field_type: field.value_type(),
                        lowered: lowered_field_expression(pointer, &field),
                        offset_bytes: field.offset,
                    };
                    parts.extend(compiled[id].at(&argument).map_err(ClickError::new)?);
                }
            }
            Self::Cases { datatype, variants } => {
                let mut arms = Vec::new();
                let mut variables = Vec::new();
                let mut guarded = false;
                for variant in variants {
                    let mut bindings = Vec::new();
                    let mut guards = Vec::new();
                    for field in &variant.fields {
                        let binding = SurfaceBinder::fresh();
                        if let Some(id) = field
                            && let Some(guard) = compiled[id]
                                .at(&binding.reference())
                                .map_err(ClickError::new)?
                        {
                            guards.push(lift_universals(guard, &mut variables)?);
                        }
                        bindings.push(binding);
                    }
                    guarded |= !guards.is_empty();
                    arms.push(AlgebraicMatchArm {
                        type_name: datatype.clone(),
                        variant: variant.name.clone(),
                        bindings,
                        body: proposition_bool_value(conjunction(guards.into_iter()))
                            .map_err(ClickError::new)?,
                    });
                }
                if guarded {
                    let mut body = bool_truth(SyntaxTerm::AlgebraicMatch {
                        scrutinee: Box::new(value),
                        arms,
                    });
                    for (ty, name, written) in variables.into_iter().rev() {
                        body = typed_quantifier(true, ty, name, written, body);
                    }
                    parts.push(body);
                }
            }
        }
        Ok(Projection {
            member: member.into(),
            receiver,
            body: (!parts.is_empty()).then(|| conjunction(parts.into_iter())),
        })
    }
}

/// Match arms are Boolean values. Quantify the entire match with fresh
/// binders for its payloads' universal clauses. Only cross conjunctions
/// and positive consequents, never an antecedent or negation.
fn lift_universals(
    body: SyntaxProposition,
    variables: &mut Vec<(ClickType, SurfaceBinder, Option<String>)>,
) -> Result<SyntaxProposition, ClickError> {
    use SyntaxProposition::*;
    Ok(match body {
        ForAll {
            click_type,
            name,
            written_name,
            body,
        } => {
            let fresh = SurfaceBinder::fresh();
            let written = written_name.or_else(|| name.written().map(str::to_owned));
            let renamed = lowering::substitute_click_proposition(
                &body,
                &BTreeMap::from([(name, fresh.reference())]),
            )
            .map_err(ClickError::new)?;
            variables.push((click_type, fresh, written));
            lift_universals(renamed, variables)?
        }
        And(left, right) => And(
            Box::new(lift_universals(*left, variables)?),
            Box::new(lift_universals(*right, variables)?),
        ),
        Implies(left, right) => Implies(left, Box::new(lift_universals(*right, variables)?)),
        other => other,
    })
}

#[cfg(test)]
mod tests;
