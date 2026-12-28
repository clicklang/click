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
use num_bigint::BigInt;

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

/// Memory a resource holds inside it, where all of `conditions` hold.
struct InsideMemory {
    conditions: Vec<SyntaxProposition>,
    clause: ResourceClause,
}

/// The memory the resource `clause` holds inside it, as plain clauses. A
/// condition `known` says holds is left out. So is memory in a `match` arm, or
/// named by a value only the resource names.
fn memory_inside(
    clause: &ResourceClause,
    definitions: &ResourceEnvironment,
    known: &impl Fn(&SyntaxProposition) -> bool,
    memory: &mut Vec<InsideMemory>,
) {
    let mut budget = 64;
    let mut pending = vec![(clause.clone(), true, Vec::new())];
    while let Some((clause, written, conditions)) = pending.pop() {
        match clause {
            ResourceClause::Named { resource, .. } => {
                pending.push((*resource, written, conditions));
            }
            clause @ (ResourceClause::OwnMemory(_) | ResourceClause::ViewMemory(_)) if !written => {
                memory.push(InsideMemory { conditions, clause });
            }
            ResourceClause::MemoryAggregate { segments, .. } if !written => {
                memory.extend(segments.into_iter().map(|segment| InsideMemory {
                    conditions: conditions.clone(),
                    clause: ResourceClause::ViewMemory(segment),
                }));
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
                let mut conditions = conditions;
                if let Some(condition) = &body.condition {
                    match crate::surface::lowering::substitute_click_proposition(
                        condition,
                        &substitutions,
                    ) {
                        Ok(condition) if known(&condition) => {}
                        Ok(condition) => conditions.push(condition),
                        Err(_) => continue,
                    }
                }
                for contained in body.contains.iter().take(budget) {
                    budget -= 1;
                    if let Ok(contained) =
                        crate::surface::verification::substitute_resource_clause_for_summary(
                            contained,
                            &substitutions,
                        )
                    {
                        pending.push((contained, false, conditions.clone()));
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
    // An integer the function returns is one value, whatever state it is
    // written in.
    let returned = Some(parsed_function.return_type().to_kernel_type())
        .filter(|ty| crate::kernel::MachineIntegerType::from_program_type(*ty).is_some())
        .map(|ty| {
            let variable =
                crate::kernel::Variable::produced(crate::kernel::Producer::EntryReadBinder, 0);
            let value = crate::kernel::symbolic_call_result(ty, variable);
            let value = SyntaxTerm::ProgramExpression(ProgramExpression::value(value));
            ("result".to_owned(), value)
        });
    let returned = returned.into_iter().collect::<BTreeMap<_, _>>();
    let returned = ContractSubstitutions::for_contract_result(&returned);
    for ensure in function.ensures.iter().chain(&function.exceptional_ensures) {
        // The condition of a clause in a contract `if` is read at entry.
        if let Some(condition) = &ensure.condition {
            collector.proposition(condition, &mut reads)?;
        }
        let mut stated = Vec::new();
        collector.set_later(true);
        match &ensure.ensure {
            Ensure::Proposition(proposition) => {
                let proposition = crate::surface::lowering::substitute_click_proposition_in(
                    proposition,
                    &returned,
                )
                .map_err(ClickError::new)?;
                collector.proposition(&proposition, &mut stated)?;
            }
            // `owns` states its input again.
            Ensure::Resource(_) if ensure.borrowed => {}
            Ensure::Resource(clause) => {
                let clause =
                    crate::surface::verification::substitute_resource_clause_for_summary_in(
                        clause, &returned,
                    )
                    .map_err(ClickError::new)?;
                collector.clause(&clause, &mut stated)?;
            }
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
    let (inside, conditional) = inside
        .into_iter()
        .partition::<Vec<_>, _>(|inside| inside.conditions.is_empty());
    let inside = inside
        .into_iter()
        .map(|inside| inside.clause)
        .collect::<Vec<_>>();
    let mut conditional_by_base: BTreeMap<&ProgramExpression, Vec<&InsideMemory>> = BTreeMap::new();
    for inside in &conditional {
        if let ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment) =
            &inside.clause
        {
            conditional_by_base
                .entry(&segment.base)
                .or_default()
                .push(inside);
        }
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
    for clause in joined.iter().chain(memory.iter().copied()) {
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
    let mut stated_under = BTreeMap::new();
    let mut bounds_under: BTreeMap<usize, StatedBounds> = BTreeMap::new();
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
                    Some(fact) => {
                        stated_under.insert(guard, fact.clone());
                        outer.assume_proposition(fact)
                    }
                    None => outer,
                };
                under.insert(guard, known);
            }
            let known = &under[&read.guard];
            let place = read_place(read, known, environment, state);
            let held_at = |place: &Option<(Address, u32)>,
                           known: &PureFactContext,
                           held: &crate::kernel::ResourceContext| {
                place.as_ref().is_some_and(|(pointer, width)| {
                    crate::kernel::holds_unchanged(state, held, pointer, *width, known)
                })
            };
            let entry = [state.resources(), &inside, &joined_held];
            if entry.iter().any(|held| held_at(&place, known, held)) {
                continue;
            }
            // Memory a resource holds only under a condition the guard gives.
            let conditional = conditional_by_base.get(&read.base).into_iter().flatten();
            if conditional.into_iter().any(|inside| {
                inside.conditions.iter().all(|condition| {
                    lower(condition, known).is_some_and(|condition| {
                        crate::kernel::proof::fact_reasoning::holds_by_lookup_or_decision(
                            known, &condition,
                        )
                    })
                }) && held_at(
                    &place,
                    known,
                    &lowered(std::slice::from_ref(&inside.clause)),
                )
            }) {
                continue;
            }
            // An index each of whose bounds is one stated comparison, its
            // terms moved from side to side.
            let mut missing = Vec::new();
            let mut guard = read.guard;
            while !bounds_under.contains_key(&guard) {
                missing.push(guard);
                if guard == 0 {
                    break;
                }
                guard = guards[guard - 1].outer;
            }
            while let Some(guard) = missing.pop() {
                let stated = if guard == 0 {
                    let mut stated = StatedBounds::default();
                    for requirement in &function.requires {
                        if let Requirement::Proposition(proposition) = requirement {
                            each_comparison(proposition, &mut |comparison| {
                                if let Some(fact) = lower(comparison, &under[&0]) {
                                    stated.add(&fact);
                                }
                            });
                        }
                    }
                    stated
                } else {
                    let mut stated = bounds_under[&guards[guard - 1].outer].clone();
                    if let Some(fact) = stated_under.get(&guard) {
                        stated.add(fact);
                    }
                    stated
                };
                bounds_under.insert(guard, stated);
            }
            let stated = &bounds_under[&read.guard];
            let known = &under[&read.guard];
            let value_type = |expression: &ProgramExpression| {
                crate::surface::proof::evaluate_program_expression_through_kernel(
                    expression,
                    &PureFactContext::new(),
                    environment,
                    state,
                    None,
                )
                .ok()
                .and_then(|value| {
                    crate::kernel::MachineIntegerType::from_program_type(value.program_type())
                })
            };
            let segments = by_base.get(&read.base).into_iter().flatten();
            if segments.take(MOST_RANGES).any(|clause| {
                let (ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment)) =
                    clause
                else {
                    return false;
                };
                let Some(ty) = index_type(&read.index, &value_type) else {
                    return false;
                };
                let of_type = |end: &ProgramExpression| {
                    value_type(end) == Some(ty) || is_small_literal(end, ty, &value_type)
                };
                if !of_type(&segment.start) || !of_type(&segment.end) {
                    return false;
                }
                let compare = |left, operator, right| SyntaxProposition::Comparison {
                    left,
                    operator,
                    right,
                };
                let native = |expression: &ProgramExpression| {
                    SyntaxTerm::ProgramExpression(expression.clone())
                };
                let exact =
                    |expression: &ProgramExpression| exact_value(expression, ty, &value_type);
                let (least, most) = crate::kernel::machine_integer::range::range(ty);
                let in_range = |value: &SyntaxTerm| {
                    [
                        (ComparisonOperator::GreaterEqual, &least),
                        (ComparisonOperator::LessEqual, &most),
                    ]
                    .map(|(operator, limit)| {
                        let limit = SyntaxTerm::IntegerContext(Box::new(
                            SyntaxTerm::IntegerLiteral(limit.to_string()),
                        ));
                        lower(&compare(value.clone(), operator, limit), known)
                    })
                };
                // The memory is held up to the machine value of its end. An
                // unsigned sum that may wrap there is not its exact value.
                let end_value = |end: &ProgramExpression| {
                    let value = exact(end);
                    let sum = matches!(value, SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..));
                    if !sum
                        || in_range(&value)
                            .iter()
                            .all(|bound| bound.as_ref().is_some_and(|bound| stated.gives(bound)))
                    {
                        value
                    } else {
                        integer_value(end)
                    }
                };
                // Both ends are values of the index's type, so an index whose
                // exact value is between them did not overflow, and comparing
                // the machine values says the same.
                let index = exact(&read.index);
                let follows = [
                    compare(
                        end_value(&segment.start),
                        ComparisonOperator::LessEqual,
                        index.clone(),
                    ),
                    compare(
                        index.clone(),
                        ComparisonOperator::LessThan,
                        end_value(&segment.end),
                    ),
                ]
                .iter()
                .all(|bound| lower(bound, known).is_some_and(|bound| stated.gives(&bound)));
                if !follows {
                    return false;
                }
                // The value is in its type's range, so only the steps inside
                // the index are left to be defined.
                let mut stated = stated.clone();
                for fact in in_range(&index).iter().flatten() {
                    stated.add(fact);
                }
                let defined = SyntaxProposition::Defined {
                    expression: native(&read.index),
                };
                let Some(defined) = lower(&defined, known).filter(|fact| stated.gives(fact)) else {
                    return false;
                };
                let mut bounded = known.clone().assume_proposition(defined);
                for (left, operator, right) in [
                    (&segment.start, ComparisonOperator::LessEqual, &read.index),
                    (&read.index, ComparisonOperator::LessThan, &segment.end),
                ] {
                    let Some(bound) =
                        lower(&compare(native(left), operator, native(right)), &bounded)
                    else {
                        return false;
                    };
                    bounded = bounded.assume_proposition(bound);
                }
                let place = read_place(read, &bounded, environment, state);
                entry.iter().any(|held| held_at(&place, &bounded, held))
            }) {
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

/// The most ranges of one base an index is compared with.
const MOST_RANGES: usize = 8;

/// Whether `expression` is a small constant that computing with a value of
/// type `ty` leaves in `ty`: one of `ty` itself, or a nonnegative `int`.
fn is_small_literal(
    expression: &ProgramExpression,
    ty: crate::kernel::MachineIntegerType,
    value_type: &impl Fn(&ProgramExpression) -> Option<crate::kernel::MachineIntegerType>,
) -> bool {
    constant_program_expression_i64(expression)
        .is_some_and(|value| (0..=i64::from(i32::MAX)).contains(&value))
        && value_type(expression)
            .is_some_and(|own| own == ty || own == crate::kernel::MachineIntegerType::Int32)
}

/// The mathematical value of the machine value of `expression`.
fn integer_value(expression: &ProgramExpression) -> SyntaxTerm {
    SyntaxTerm::Call {
        name: "to_integer".into(),
        arguments: vec![SyntaxTerm::ProgramExpression(expression.clone())].into(),
    }
}

/// The integer type of `index`, where it is computed in that type alone from
/// the values `exact_value` leaves whole. C computes nothing in a type
/// narrower than `int`.
fn index_type(
    index: &ProgramExpression,
    value_type: &impl Fn(&ProgramExpression) -> Option<crate::kernel::MachineIntegerType>,
) -> Option<crate::kernel::MachineIntegerType> {
    match index {
        // A sum that may overflow has a type, but no value to read it from.
        ProgramExpression::Add(left, right) | ProgramExpression::Subtract(left, right) => {
            let left = index_type(left, value_type)?;
            (is_small_literal(right, left, value_type) || index_type(right, value_type)? == left)
                .then_some(left)
        }
        index => value_type(index).filter(|ty| {
            crate::kernel::machine_integer::range::range(*ty).1 >= BigInt::from(i32::MAX)
        }),
    }
}

/// The mathematical value of `expression`, through each sum and difference of
/// type `ty` at its head.
fn exact_value(
    expression: &ProgramExpression,
    ty: crate::kernel::MachineIntegerType,
    value_type: &impl Fn(&ProgramExpression) -> Option<crate::kernel::MachineIntegerType>,
) -> SyntaxTerm {
    let part = |expression: &ProgramExpression| Box::new(exact_value(expression, ty, value_type));
    let same = || index_type(expression, value_type) == Some(ty);
    match expression {
        ProgramExpression::Add(left, right) if same() => SyntaxTerm::Add(part(left), part(right)),
        ProgramExpression::Subtract(left, right) if same() => {
            SyntaxTerm::Subtract(part(left), part(right))
        }
        expression => integer_value(expression),
    }
}

type AffineTerms = BTreeMap<crate::kernel::proof::integer_arithmetic::IntegerAffineAtom, BigInt>;

/// The tightest stated comparison `terms + constant <= 0` for each `terms`.
#[derive(Clone, Default)]
struct StatedBounds(crate::persistent::PersistentMap<AffineTerms, BigInt>);

impl StatedBounds {
    fn add(&mut self, fact: &Proposition) {
        use crate::kernel::proof::integer_arithmetic::{
            IntegerAffineRelation, integer_affine_claims,
        };
        each_conjunct(fact, &mut |fact| {
            for claim in integer_affine_claims(fact) {
                if claim.relation == IntegerAffineRelation::Equal {
                    let opposite = claim.terms.iter().map(|(atom, by)| (atom.clone(), -by));
                    self.add_bound(opposite.collect(), -&claim.constant);
                }
                self.add_bound(claim.terms, claim.constant);
            }
            true
        });
    }

    fn add_bound(&mut self, terms: AffineTerms, constant: BigInt) {
        if self.0.get(&terms).is_none_or(|known| *known < constant) {
            self.0.insert(terms, constant);
        }
    }

    /// Whether each part of `goal` is one stated comparison, or one at least
    /// as tight with the same terms, or the range of a machine value's type.
    fn gives(&self, goal: &Proposition) -> bool {
        use crate::kernel::proof::integer_arithmetic::{
            IntegerAffineRelation, integer_affine_claims, integer_affine_machine_values,
        };
        let zero = BigInt::from(0);
        each_conjunct(goal, &mut |goal| {
            crate::instrumentation::record_deterministic_work(1);
            integer_affine_claims(goal).into_iter().any(|claim| {
                if claim.terms.is_empty() {
                    return match claim.relation {
                        IntegerAffineRelation::Equal => claim.constant == zero,
                        IntegerAffineRelation::LessEqual => claim.constant <= zero,
                    };
                }
                claim.relation == IntegerAffineRelation::LessEqual
                    && (self
                        .0
                        .get(&claim.terms)
                        .is_some_and(|known| *known >= claim.constant)
                        || claim.terms.len() == 1
                            && integer_affine_machine_values(goal).iter().any(|value| {
                                let mut range = Self::default();
                                for upper in [false, true] {
                                    range.add(&crate::kernel::machine_integer::range::range_fact(
                                        value, upper,
                                    ));
                                }
                                range
                                    .0
                                    .get(&claim.terms)
                                    .is_some_and(|known| *known >= claim.constant)
                            }))
            })
        })
    }
}

/// Whether `check` holds of each part of a conjunction.
fn each_conjunct(proposition: &Proposition, check: &mut impl FnMut(&Proposition) -> bool) -> bool {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            Proposition::And(left, right) => pending.extend([&**right, &**left]),
            part => {
                if !check(part) {
                    return false;
                }
            }
        }
    }
    true
}

/// The comparisons that hold wherever `proposition` does.
fn each_comparison(proposition: &SyntaxProposition, visit: &mut impl FnMut(&SyntaxProposition)) {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::And(left, right) => pending.extend([&**right, &**left]),
            SyntaxProposition::Comparison { .. } => visit(proposition),
            _ => {}
        }
    }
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
