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
//!
//! The check runs once the function's entry state is built. The kernel then
//! says whether what is held there covers a read, from its address and the
//! facts the read is made under, however the two are spelled.

use super::*;

/// The built-in resources that let their holder acquire shared memory.
fn acquires_shared_memory(name: &str) -> bool {
    matches!(name, "mutex_use" | "subscriber")
}

/// The declared resources whose bodies hold a right to acquire shared memory,
/// at any depth and in any arm. Linear in the bodies.
pub(in crate::surface) fn resources_acquiring_shared_memory(
    definitions: &BTreeMap<String, ResourceDefinition>,
) -> BTreeSet<String> {
    let mut holders: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut holding = BTreeSet::new();
    let mut pending: Vec<&str> = Vec::new();
    for (owner, definition) in definitions {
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
        if holding.insert(name.to_owned()) {
            pending.extend(holders.get(name).into_iter().flatten());
        }
    }
    holding
}

/// The right `clause` gives its holder, as a refusal names it.
fn right_held_by(clause: &ResourceClause, definitions: &ResourceEnvironment) -> Option<String> {
    let mut found = None;
    each_owned_name(clause, &mut |name| {
        if found.is_some() {
        } else if acquires_shared_memory(name) {
            found = Some(format!("`{name}`"));
        } else if definitions.acquires_shared_memory(name) {
            found = Some(format!(
                "`{name}`, which can hold a `mutex_use` or `subscriber`"
            ));
        }
    });
    found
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

/// The memory the resource `clause` holds inside it, as plain clauses. A body
/// behind a condition counts where `known` says the condition holds. Memory in
/// a `match` arm, or named by a value only the resource names, is left out.
fn memory_inside(
    clause: &ResourceClause,
    definitions: &ResourceEnvironment,
    known: &impl Fn(&SyntaxProposition) -> bool,
    memory: &mut Vec<ResourceClause>,
) {
    let mut budget = 64;
    let mut pending = vec![(clause.clone(), true)];
    while let Some((clause, written)) = pending.pop() {
        match clause {
            ResourceClause::Named { resource, .. } => pending.push((*resource, written)),
            clause @ (ResourceClause::OwnMemory(_) | ResourceClause::ViewMemory(_)) if !written => {
                memory.push(clause);
            }
            ResourceClause::MemoryAggregate { segments, .. } if !written => {
                memory.extend(segments.into_iter().map(ResourceClause::ViewMemory));
            }
            ResourceClause::Declared {
                name,
                arguments,
                resource_type_arguments,
                resource_arguments,
                ..
            } if resource_type_arguments.is_empty() && resource_arguments.is_empty() => {
                let Some((definition, body)) = definitions
                    .get(&name)
                    .and_then(|definition| Some((definition, definition.composite_body()?)))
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
                let held = body.condition.as_ref().is_none_or(|condition| {
                    crate::surface::lowering::substitute_click_proposition(
                        condition,
                        &substitutions,
                    )
                    .is_ok_and(|condition| known(&condition))
                });
                if !held {
                    continue;
                }
                for contained in body.contains.iter().take(budget) {
                    budget -= 1;
                    if let Ok(contained) =
                        crate::surface::verification::substitute_resource_clause_for_summary(
                            contained,
                            &substitutions,
                        )
                    {
                        pending.push((contained, false));
                    }
                }
            }
            _ => {}
        }
    }
}

/// The ranges that `memory`'s clauses make up together, where one ends at the
/// expression the next starts at. An index between the outer bounds is on one
/// side or the other of each place they meet, so some piece holds it.
fn joined_ranges(memory: &[&ResourceClause]) -> Vec<ResourceClause> {
    let segments = memory
        .iter()
        .filter_map(|clause| match clause {
            ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment)
                if segment.state == ContractSegmentState::Current =>
            {
                Some(segment)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let by_start = segments
        .iter()
        .enumerate()
        .map(|(at, segment)| ((&segment.base, &segment.start), at))
        .collect::<BTreeMap<_, _>>();
    // The last piece of the chain from each piece. Chains may meet, and may
    // come back to a piece they went through, so each piece is followed once.
    let mut last = vec![None; segments.len()];
    for first in 0..segments.len() {
        let mut chain = Vec::new();
        let mut at = first;
        let end = loop {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(end) = last[at] {
                break end;
            }
            last[at] = Some(at);
            chain.push(at);
            let segment = segments[at];
            match by_start.get(&(&segment.base, &segment.end)) {
                Some(&next)
                    if segments[next].stored_element_width() == segment.stored_element_width() =>
                {
                    at = next;
                }
                _ => break at,
            }
        };
        for piece in chain {
            last[piece] = Some(end);
        }
    }
    let mut joined = Vec::new();
    for (first, last) in segments.iter().zip(last) {
        let last = segments[last.expect("every chain was followed")];
        if !std::ptr::eq(*first, last) {
            joined.push(ResourceClause::ViewMemory(ContractSegment {
                end: last.end.clone(),
                ..(*first).clone()
            }));
        }
    }
    joined
}

/// Refuse a contract that reads memory its function may share, before the
/// function ends, without owning or viewing it at entry. `state` is the
/// function's entry state and `known` what its requirements say there.
pub(in crate::surface) fn refuse_shared_entry_reads(
    function: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    resources: &ResourceEnvironment,
    state: &ExecutionState,
    arguments: &[ProgramExpression],
    known: &PureFactContext,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<(), ClickError> {
    let inputs = || {
        let owned = function.requires.iter().filter_map(|it| match it {
            Requirement::Resource(resource) => Some(resource),
            _ => None,
        });
        owned.chain(function.iterated_views.iter().map(|view| &view.element))
    };
    let Some(right) = inputs().find_map(|clause| right_held_by(clause, resources)) else {
        return Ok(());
    };
    let name = function.signature().name();
    let _places = ParameterPlaceScope::enter(function);
    let parameters = parsed_function.parameters();
    let globals = parsed_function.global_declarations();
    let is_static_scalar = |name: &crate::kernel::BindingName| {
        globals.object_type(name).is_some()
            && !parameters
                .iter()
                .any(|parameter| parameter.matches_binding(name))
    };
    let mut reads = Vec::new();
    let mut collector =
        ResourceReadCollector::for_contract(spec_definitions, name, Box::new(is_static_scalar));
    for requirement in &function.requires {
        match requirement {
            Requirement::Resource(clause) => collector.clause(clause, &mut reads)?,
            Requirement::Proposition(proposition) => {
                collector.proposition(proposition, &mut reads)?;
            }
            Requirement::LoadableSegment { segment } => {
                let segment = ResourceClause::ViewMemory(segment.clone());
                collector.clause(&segment, &mut reads)?;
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
        collector.set_later(true);
        match &ensure.ensure {
            Ensure::Proposition(proposition) => collector.proposition(proposition, &mut stated)?,
            // `owns` states its input again.
            Ensure::Resource(_) if ensure.borrowed => {}
            Ensure::Resource(clause) => collector.clause(clause, &mut stated)?,
        }
        collector.set_later(false);
        reads.extend(stated.into_iter().filter(|read| read.at_entry));
    }
    // An element reached through an array object is recorded by itself.
    reads.retain(|read| !read.array_object);
    if reads.is_empty() {
        return Ok(());
    }

    let binding = ParameterBinding::new(parameters, arguments).with_globals(&globals);
    let values = crate::surface::lowering::parameter_values(binding)?;
    let no_arrays = ClickArrayRefs::new();
    let environment = ContractEnvironment::new(&values, &no_arrays).with_parameters(binding);
    let lower = |proposition: &SyntaxProposition, known: &PureFactContext| {
        crate::surface::proof::lower_fixed_state_proposition_through_kernel(
            proposition,
            known,
            environment,
            FixedStateFrame::new(state, state, None, &RecordedStates::new()),
            spec_definitions,
        )
        .ok()
    };
    let holds = |condition: &SyntaxProposition| {
        lower(condition, known).is_some_and(|condition| {
            crate::kernel::proof::fact_reasoning::holds_by_lookup_or_decision(known, &condition)
        })
    };
    let mut inside = Vec::new();
    for clause in inputs() {
        memory_inside(clause, resources, &holds, &mut inside);
    }
    let memory = inputs()
        .map(ResourceClause::without_name)
        .chain(&inside)
        .collect::<Vec<_>>();
    let joined = joined_ranges(&memory);
    let spans = known.clone().assume_entry_clause_spans();
    let lowered = |clauses: &[ResourceClause]| {
        clauses.iter().fold(
            crate::kernel::ResourceContext::new_with_equalities(known),
            |held, clause| {
                match crate::surface::lowering::lower_resource_clause_at_state_with_assumptions(
                    clause, binding, state, None, &spans, None,
                ) {
                    Ok(fact) => held.unchecked_with_fact(fact),
                    Err(_) => held,
                }
            },
        )
    };
    let (inside, joined_held) = (lowered(&inside), lowered(&joined));
    let mut by_base: BTreeMap<&ProgramExpression, Vec<ResourceClause>> = BTreeMap::new();
    for clause in memory.iter().copied().chain(&joined) {
        if let ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment) = clause {
            by_base
                .entry(&segment.base)
                .or_default()
                .push(clause.clone());
        }
    }

    // What is known where each guard counts, worked out as reads need it.
    let guards = collector.into_guards();
    let mut under = BTreeMap::from([(0, known.clone())]);
    for read in &reads {
        let mut near = None;
        if !read.unplaced {
            let mut missing = Vec::new();
            let mut guard = read.guard;
            while !under.contains_key(&guard) {
                missing.push(guard);
                guard = guards[guard - 1].outer;
            }
            while let Some(guard) = missing.pop() {
                let ReadGuard {
                    outer,
                    proposition,
                    holds,
                } = &guards[guard - 1];
                let outer = under[outer].clone();
                let negated;
                let stated = if *holds {
                    proposition
                } else {
                    negated = SyntaxProposition::Not(Box::new(proposition.clone()));
                    &negated
                };
                let known = match lower(stated, &outer) {
                    Some(fact) => outer.assume_proposition(fact),
                    None => outer,
                };
                under.insert(guard, known);
            }
            let known = &under[&read.guard];
            let place = read_place(read, known, environment, state);
            let held = place.is_some_and(|(pointer, width)| {
                [state.resources(), &inside, &joined_held]
                    .into_iter()
                    .any(|held| crate::kernel::holds_unchanged(state, held, &pointer, width, known))
            });
            if held {
                continue;
            }
            if let Some(clauses) = by_base.get(&read.base) {
                let analysis = analyze_resource_fact_read_authority(
                    read,
                    clauses,
                    known,
                    environment,
                    &state.program_point(),
                    spec_definitions,
                );
                if analysis.covered {
                    continue;
                }
                near = analysis.notes.into_iter().next();
            }
        }
        let near = near.map_or_else(String::new, |note| format!("\nnote: {note}"));
        return Err(ClickError::new(format!(
            "the contract of `{name}` uses the value `{}` had at entry, but `{name}` neither owns nor views that memory then\nnote: `{name}` holds {right}, so other threads may change that memory before `{name}` acquires it{near}\nhelp: own or view the memory at entry; if a mutex or publication protects it, state the value as a field of the protected resource instead",
            read.expression
        ))
        .with_kind(ClickErrorKind::Type));
    }
    Ok(())
}

/// The bytes `read` reads in `state`, where they can be computed.
fn read_place(
    read: &ResourceFactRead,
    known: &PureFactContext,
    environment: ContractEnvironment<'_>,
    state: &ExecutionState,
) -> Option<(Address, u32)> {
    let evaluate = |expression: &ProgramExpression| {
        crate::surface::proof::evaluate_program_expression_through_kernel(
            expression,
            known,
            environment,
            state,
            None,
        )
        .ok()
    };
    let base = evaluate(&read.base)?;
    let width = match read.extent {
        Some(crate::kernel::AccessExtent::Bytes(bytes)) => bytes,
        Some(crate::kernel::AccessExtent::Object(_)) => return None,
        None => base.program_type().pointee_width()?,
    };
    if width == 0 {
        return None;
    }
    let place = if read.index == crate::kernel::program_expression::int32_literal(0) {
        base
    } else {
        evaluate(&ProgramExpression::AddressOf(Box::new(
            ProgramExpression::Index(Box::new(read.base.clone()), Box::new(read.index.clone())),
        )))?
    };
    Some((place.pointer()?.address().clone(), width))
}
