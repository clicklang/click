//! Entry reads of memory a function may share.
//!
//! A function that holds a `mutex_use` or a `subscriber` can acquire memory
//! that other threads write until it does. A value such memory had when the
//! function was called says nothing of the value it acquires, and neither the
//! function nor its caller could read it. A contract that states one would
//! let the first acquisition be taken for that value. So such a contract may
//! read, before the function ends, only memory the function owns or views at
//! entry.
//!
//! Inside a body no rule is needed. A thread forgets the protected memory at
//! each release, so only a contract can carry an entry value out.

use super::*;

/// The built-in resources that let their holder acquire shared memory.
fn acquires_shared_memory(name: &str) -> bool {
    matches!(name, "mutex_use" | "subscriber")
}

/// The declared resources whose bodies hold a right to acquire shared memory,
/// at any depth and in any arm.
pub(super) struct SharedRights<'a>(BTreeSet<&'a str>);

impl<'a> SharedRights<'a> {
    pub(super) fn new(definitions: &BTreeMap<&'a str, &'a ResourceDefinition>) -> Self {
        let mut holders: BTreeMap<&str, Vec<&'a str>> = BTreeMap::new();
        let mut holding = Self(BTreeSet::new());
        let mut pending = Vec::new();
        for (&owner, definition) in definitions {
            let mut bodies = definition.composite_body().into_iter().collect::<Vec<_>>();
            while let Some(body) = bodies.pop() {
                for child in &body.children {
                    holders.entry(&child.resource).or_default().push(owner);
                }
                for clause in &body.contains {
                    crate::instrumentation::record_deterministic_work(1);
                    each_owned_name(clause, &mut |name| {
                        if acquires_shared_memory(name) {
                            pending.push(owner);
                        } else {
                            holders.entry(name).or_default().push(owner);
                        }
                    });
                }
                bodies.extend(
                    body.matched
                        .iter()
                        .flat_map(|matched| matched.arms.iter().map(|arm| &arm.body)),
                );
            }
        }
        while let Some(name) = pending.pop() {
            if holding.0.insert(name) {
                pending.extend(holders.get(name).into_iter().flatten());
            }
        }
        holding
    }

    /// The right `clause` gives its holder, as a refusal names it.
    fn held_by(&self, clause: &ResourceClause) -> Option<String> {
        let mut found = None;
        each_owned_name(clause, &mut |name| {
            if found.is_none() && (acquires_shared_memory(name) || self.0.contains(name)) {
                found = Some(if acquires_shared_memory(name) {
                    format!("`{name}`")
                } else {
                    format!("`{name}`, which can hold a `mutex_use` or `subscriber`")
                });
            }
        });
        found
    }
}

/// Every resource `clause` owns by name, including the resource types it is
/// applied to.
fn each_owned_name<'c>(clause: &'c ResourceClause, visit: &mut impl FnMut(&'c str)) {
    match clause {
        ResourceClause::Conditional { resource, .. }
        | ResourceClause::Named { resource, .. }
        | ResourceClause::Quantified { resource, .. } => each_owned_name(resource, visit),
        ResourceClause::Declared {
            name,
            resource_type_arguments,
            ..
        } => {
            visit(name);
            for argument in resource_type_arguments {
                each_owned_name(argument, visit);
            }
        }
        ResourceClause::ViewMemory(_)
        | ResourceClause::OwnMemory(_)
        | ResourceClause::MemoryAggregate { .. }
        | ResourceClause::Iterated(_) => {}
    }
}

/// The memory `clause` owns or views, as plain clauses: its own, and that of
/// the resources whose bodies it opens. Memory behind a guard, a `match` arm
/// or a value only the resource names is left out.
fn entry_memory(
    clause: &ResourceClause,
    definitions: &BTreeMap<&str, &ResourceDefinition>,
    memory: &mut Vec<ResourceClause>,
) {
    const DEPTH: usize = 4;
    let mut budget = 64;
    let mut pending = vec![(clause.clone(), 0)];
    while let Some((clause, depth)) = pending.pop() {
        match clause {
            ResourceClause::Named { resource, .. } => pending.push((*resource, depth)),
            clause @ (ResourceClause::OwnMemory(_) | ResourceClause::ViewMemory(_)) => {
                memory.push(clause);
            }
            ResourceClause::MemoryAggregate { segments, .. } => {
                memory.extend(segments.into_iter().map(ResourceClause::ViewMemory));
            }
            ResourceClause::Declared {
                name,
                arguments,
                resource_type_arguments,
                resource_arguments,
                ..
            } if depth < DEPTH
                && resource_type_arguments.is_empty()
                && resource_arguments.is_empty() =>
            {
                let Some((definition, body)) = definitions
                    .get(name.as_str())
                    .and_then(|definition| Some((definition, definition.composite_body()?)))
                    .filter(|(_, body)| body.condition.is_none())
                else {
                    continue;
                };
                // A field or witness is not a name the contract can use, so
                // it must not be taken for one that is spelled alike.
                let own_names = body
                    .fields
                    .iter()
                    .map(ResourceFieldDefinition::name)
                    .chain(body.witnesses.iter().map(ResourceWitness::name))
                    .map(|name| {
                        let hidden = SurfaceBinder::fresh().kernel_name();
                        let hidden = ProgramExpression::Variable(hidden);
                        (name.to_owned(), SyntaxTerm::ProgramExpression(hidden))
                    });
                let substitutions = definition
                    .parameters()
                    .iter()
                    .map(|parameter| parameter.name().to_owned())
                    .zip(arguments)
                    .chain(own_names)
                    .collect::<BTreeMap<_, _>>();
                for contained in body.contains.iter().take(budget) {
                    budget -= 1;
                    if let Ok(contained) =
                        crate::surface::verification::substitute_resource_clause_for_summary(
                            contained,
                            &substitutions,
                        )
                    {
                        pending.push((contained, depth + 1));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Refuse a contract that reads memory its function may share, before the
/// function ends, without owning or viewing it at entry.
pub(super) fn validate(
    function: &FunctionBlock,
    rights: &SharedRights<'_>,
    resource_definitions: &BTreeMap<&str, &ResourceDefinition>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    functions: &BTreeMap<&str, &ClickFunctionDefinition>,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<(), ClickError> {
    let inputs = || {
        let owned = function.requires.iter().filter_map(|it| match it {
            Requirement::Resource(resource) => Some(resource),
            _ => None,
        });
        owned.chain(function.iterated_views.iter().map(|view| &view.element))
    };
    let Some(right) = inputs().find_map(|clause| rights.held_by(clause)) else {
        return Ok(());
    };
    let name = function.signature().name();
    let _places = ParameterPlaceScope::enter(function);
    let mut reads = Vec::new();
    let mut collector = ResourceReadCollector::for_contract(predicates, functions, name);
    for requirement in &function.requires {
        match requirement {
            Requirement::Resource(clause) => collector.clause(clause, &mut reads)?,
            Requirement::Proposition(proposition) => {
                collector.proposition(proposition, &mut reads)?;
            }
            Requirement::LoadableSegment { segment } => {
                collect_clause_base_reads(&segment.base, &mut reads);
                for bound in [&segment.start, &segment.end] {
                    collect_resource_fact_reads_from_program_expression(bound, &mut reads);
                }
            }
        }
    }
    for view in &function.iterated_views {
        collector.clause(&view.element, &mut reads)?;
    }
    for ensure in function.ensures.iter().chain(&function.exceptional_ensures) {
        // The condition of a clause in a contract `if` is read at entry.
        if let Some(condition) = &ensure.condition {
            collector.proposition(condition, &mut reads)?;
        }
        let mut stated = Vec::new();
        match &ensure.ensure {
            Ensure::Proposition(proposition) => collector.proposition(proposition, &mut stated)?,
            // `owns` states its input again.
            Ensure::Resource(_) if ensure.borrowed => {}
            Ensure::Resource(clause) => collector.clause(clause, &mut stated)?,
        }
        reads.extend(stated.into_iter().filter(|read| read.at_entry));
    }
    // An element reached through an array object is recorded by itself.
    reads.retain(|read| !read.array_object);
    if reads.is_empty() {
        return Ok(());
    }

    let mut memory = Vec::new();
    for clause in inputs() {
        entry_memory(clause, resource_definitions, &mut memory);
    }
    let parameters = function.signature().parameters();
    let values = pure_theorem_parameter_values(parameters);
    let at = crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new());
    let array_refs = pure_theorem_array_refs(parameters, &values, &at);
    let environment = ContractEnvironment::new(&values, &array_refs);
    let mut stated = Vec::new();
    for requirement in &function.requires {
        if let Requirement::Proposition(proposition) = requirement {
            collect_resource_fact_scalar_assumptions_from_proposition(
                proposition,
                predicates,
                environment,
                &at,
                spec_definitions,
                &mut Vec::new(),
                &mut stated,
                name,
            )?;
        }
    }
    let assumptions = stated
        .into_iter()
        .fold(PureFactContext::new(), |context, scalar| {
            context.assume_proposition(scalar.proposition)
        });
    let named_cells = clauses_by_first_cell(&memory);
    let mut by_base: BTreeMap<&ProgramExpression, Vec<ResourceClause>> = BTreeMap::new();
    for clause in &memory {
        if let ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment) = clause {
            by_base
                .entry(&segment.base)
                .or_default()
                .push(clause.clone());
        }
    }
    for read in &reads {
        let covered = |memory: &[ResourceClause]| {
            analyze_resource_fact_read_authority(
                read,
                memory,
                &assumptions,
                environment,
                &at,
                spec_definitions,
            )
            .covered
        };
        let named = named_cells.get(&(&read.base, &read.index));
        // Only a clause that spells the address differently needs the scan of
        // every clause, and a read that needs it is nearly always refused.
        if named.is_some_and(|clause| covered(std::slice::from_ref(*clause)))
            || by_base
                .get(&read.base)
                .is_some_and(|clauses| covered(clauses))
            || covered(&memory)
        {
            continue;
        }
        return Err(ClickError::new(format!(
            "the contract of `{name}` uses the value `{}` had at entry, but `{name}` neither owns nor views that memory then\nnote: `{name}` holds {right}, so other threads may change that memory before `{name}` acquires it\nhelp: own or view the memory at entry; if a mutex or publication protects it, state the value as a field of the protected resource instead",
            read.expression
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Why the contract of `f` is refused, if it is.
    fn refusal(clauses: &str) -> Option<String> {
        let source = format!(
            "predicate low(p: int32*) {{ p[0] < 9 }}
             function first(p: int32*) -> int32 {{ p[0] }}
             resource cell(p: int32*) {{ owns p[0..1]; }}
             resource kept(p: int32*) {{ field value: int32; owns p[0..1]; fact p[0] == value; }}
             resource right(m: void*) {{ owns mutex_use(m); }}
             resource nested(m: void*) {{ owns right(m); }}
             int32 f(void* m, int32* p, int32* value, int32 n) {{ {clauses} ensures result == 0; }}"
        );
        let error = parser::parse(&source).err()?;
        let message = error.message().to_owned();
        assert!(
            message.contains("neither owns nor views"),
            "{clauses}: {message}"
        );
        Some(message)
    }

    #[test]
    fn a_contract_that_can_lock_reads_only_memory_it_holds_at_entry() {
        for clause in [
            "requires p[0] == 5;",
            "requires *p == 5;",
            "requires *(&p[1]) == 5;",
            "requires low(p);",
            "requires first(p) == 5;",
            "requires n == 1 implies p[n] == 5;",
            "requires forall (k: int32) { 0 <= k and k < n implies p[k] == 0 };",
            "ensures p[0] == old(p[0]);",
            "ensures result == at(function.entry, p[0]);",
            "ensures result == at(statement(0).entry, p[0]);",
            "ensures at(function.entry, low(p));",
            "ensures (let x = old(p[0]); x) == result;",
            "ensures old(p)[0] == result;",
            // One cell held says nothing of its neighbour, and a cell the
            // function only returns was not held at entry.
            "owns p[1..2]; requires p[0] == 5;",
            "produces p[0..1]; ensures p[0] == old(p[0]);",
            // The resource's field `value` is not the parameter `value`.
            "owns held: kept(p); requires value[0] == 5;",
        ] {
            for right in ["mutex_use(m)", "right(m)", "nested(m)"] {
                assert!(
                    refusal(&format!("owns {right}; {clause}")).is_some(),
                    "{right}: {clause}"
                );
            }
            // Without the right nothing is shared.
            assert_eq!(refusal(clause), None, "{clause}");
        }
    }

    #[test]
    fn a_contract_that_can_lock_may_read_what_it_holds() {
        for clause in [
            "owns p[0..1]; requires p[0] == 5; ensures p[0] == old(p[0]);",
            "views p[0..1]; requires low(p); requires first(p) == 5;",
            "owns cell(p); requires p[0] == 5;",
            "owns held: kept(p); requires p[0] == 5;",
            "requires 0 <= n; owns p[0..n];
             requires forall (k: int32) { 0 <= k and k < n implies p[k] == 0 };",
            // An address, and a value at exit.
            "requires separate(memory(p[0..1]), memory(value[0..1]));",
            "requires &p[1] != value;",
            "ensures p[0] == p[0];",
        ] {
            assert_eq!(
                refusal(&format!("owns mutex_use(m); {clause}")),
                None,
                "{clause}"
            );
        }
    }
}
