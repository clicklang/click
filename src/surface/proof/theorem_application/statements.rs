//! The statements visible in one lexical proof. Forks of the proof share
//! declarations. Arguments, evidence, read points and checked propositions
//! belong to individual applications and are never stored here.
use super::*;
use crate::surface::lowering::{ElaboratedProofClause, StatementClause, StatementParameters};
use std::collections::HashMap;
use std::sync::Mutex;

type Specializations = HashMap<(String, generics::TypeSubstitution), Arc<Statement>>;

pub(in crate::surface::proof) struct TheoremScope<'a> {
    pub(in crate::surface::proof) environment: &'a TheoremEnvironment,
    definitions: SpecDefinitions<'a>,
    statements: Mutex<Specializations>,
}

impl<'a> TheoremScope<'a> {
    pub(in crate::surface::proof) fn new(
        environment: &'a TheoremEnvironment,
        definitions: SpecDefinitions<'a>,
    ) -> Self {
        Self {
            environment,
            definitions,
            statements: Mutex::default(),
        }
    }

    /// The proof has one immutable set of signatures, bounds and layouts.
    /// Lookup and type inference precede this operation on *every* use.
    /// No statement of an unreferenced library theorem is copied or typed.
    pub(super) fn statement(
        &self,
        declaration: &TheoremDefinition,
        types: generics::TypeSubstitution,
    ) -> Result<Arc<Statement>, String> {
        use std::collections::hash_map::Entry;
        let mut statements = self.statements.lock().expect("theorem declarations");
        let key = (declaration.name().to_owned(), types);
        let entry = match statements.entry(key) {
            Entry::Occupied(slot) => return Ok(Arc::clone(slot.get())),
            Entry::Vacant(slot) => slot,
        };
        let definition = specialize_statement(declaration, &entry.key().1, self.definitions)?;
        let statement = Arc::new(Statement::new(definition));
        entry.insert(Arc::clone(&statement));
        Ok(statement)
    }

    pub(super) fn elaborate<'c>(
        &self,
        statement: &Statement,
        clause: &'c StatementClause,
    ) -> &'c ElaboratedProofClause {
        statement.parameters.elaborate(clause, self.definitions)
    }
}

pub(super) struct Statement {
    pub(super) definition: TheoremDefinition,
    pub(super) parameters: StatementParameters,
    pub(super) requirements: Result<Vec<StatementClause>, String>,
    pub(super) conclusions: Vec<Option<StatementClause>>,
}

impl Statement {
    fn new(definition: TheoremDefinition) -> Self {
        let parameters = StatementParameters::new(
            definition.parameters(),
            pure_theorems::theorem_native_parameter_types(&definition),
        );
        // Preserve the position of a resource premise and the original
        // diagnostic order. A malformed conclusion is reported only after
        // the caller has supplied the required premises.
        let requirements = pure_theorems::theorem_requirement_propositions(&definition)
            .map(|clauses| clauses.into_iter().map(StatementClause::new).collect())
            .map_err(|error| error.message);
        let conclusions = definition
            .ensures()
            .iter()
            .map(|ensure| match ensure.ensure() {
                Ensure::Proposition(clause) => Some(StatementClause::new(clause.clone())),
                _ => None,
            })
            .collect();
        Self {
            definition,
            parameters,
            requirements,
            conclusions,
        }
    }
}
