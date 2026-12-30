use super::*;
use crate::surface::PredicateEnvironment;
use std::collections::BTreeSet;

pub(in crate::surface) fn program_expression_uses_variable(
    expression: &ProgramExpression,
    variable: &(impl binders::BinderKey + ?Sized),
) -> bool {
    match expression {
        ProgramExpression::Variable(name) => match (name, variable.binder_key()) {
            (
                crate::kernel::BindingName::Named(name),
                Some(binders::BinderKeyRef::Written(variable)),
            ) => name == variable,
            (
                crate::kernel::BindingName::Generated(id),
                Some(binders::BinderKeyRef::Generated(variable)),
            ) => id == variable,
            _ => false,
        },
        _ => crate::kernel::program_expression::any_child(expression, |child| {
            program_expression_uses_variable(child, variable)
        }),
    }
}

pub(in crate::surface) fn contains_old_expression(expression: &SyntaxTerm) -> bool {
    search_expression(expression, ExpressionSearch::Old)
}

/// Whether the expression reads any part of itself at a state it names.
pub(super) fn contains_state_selector(expression: &SyntaxTerm) -> bool {
    contains_old_expression(expression)
        || search_expression(expression, ExpressionSearch::At(&|_| true))
}

#[derive(Clone, Copy)]
enum ExpressionSearch<'a> {
    Old,
    Count,
    At(&'a dyn Fn(&ProgramPointSelector) -> bool),
}

impl ExpressionSearch<'_> {
    fn matches_selector(self, selector: &ProgramPointSelector) -> bool {
        matches!(self, Self::At(later) if later(selector))
    }
}

/// Immediate inputs for contract analysis. Array projections expose only
/// their base here. Analyses needing lowered reads or indexes handle those
/// explicitly. Resource subjects have their own traversal rules.
#[derive(Clone, Copy)]
pub(in crate::surface) enum AnalysisInput<'a> {
    Term(&'a SyntaxTerm),
    Proposition(&'a SyntaxProposition),
    Resource(&'a ResourceSubject),
}

impl<'a> AnalysisInput<'a> {
    pub(in crate::surface) fn for_each_child(self, mut visit: impl FnMut(Self)) {
        self.any_child(|input| {
            visit(input);
            false
        });
    }

    /// Visit inputs in order, stopping at the first error.
    pub(super) fn try_for_each_child<E>(
        self,
        mut visit: impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut result = Ok(());
        self.any_child(|child| {
            result = visit(child);
            result.is_err()
        });
        result
    }

    pub(in crate::surface) fn any_child(self, mut visit: impl FnMut(Self) -> bool) -> bool {
        match self {
            Self::Term(term) => Self::term_inputs(term, visit),
            Self::Resource(_) => false,
            Self::Proposition(prop) => {
                use SyntaxProposition as P;
                match prop {
                    P::Value(term)
                    | P::FloatClassification {
                        expression: term, ..
                    }
                    | P::Defined { expression: term }
                    | P::IsA { pointer: term, .. } => visit(Self::Term(term)),
                    P::Comparison { left, right, .. } => {
                        visit(Self::Term(left)) || visit(Self::Term(right))
                    }
                    P::Separate { left, right }
                    | P::Contains {
                        parent: left,
                        child: right,
                    } => visit(Self::Resource(left)) || visit(Self::Resource(right)),
                    P::ResourceViewable { resource } => visit(Self::Resource(resource)),
                    P::Loadable { .. } => false,
                    P::At {
                        proposition: body, ..
                    }
                    | P::Not(body)
                    | P::ForAll { body, .. }
                    | P::Exists { body, .. } => visit(Self::Proposition(body)),
                    P::And(left, right) | P::Or(left, right) | P::Implies(left, right) => {
                        visit(Self::Proposition(left)) || visit(Self::Proposition(right))
                    }
                    P::RangeAll {
                        start, end, body, ..
                    }
                    | P::RangeAny {
                        start, end, body, ..
                    } => {
                        visit(Self::Term(start))
                            || visit(Self::Term(end))
                            || visit(Self::Proposition(body))
                    }
                    P::PredicateCall { arguments, .. } => {
                        arguments.iter().any(|arg| visit(Self::Term(arg)))
                    }
                }
            }
        }
    }

    fn term_inputs(term: &'a SyntaxTerm, mut visit: impl FnMut(Self) -> bool) -> bool {
        use SyntaxTerm as T;
        let mut has = |child| visit(Self::Term(child));
        match term {
            T::MachineContext(_, inner)
            | T::IntegerContext(inner)
            | T::Old(inner)
            | T::Package { operand: inner, .. }
            | T::TypeOf(inner)
            | T::Exact(inner)
            | T::Negate(inner)
            | T::BitwiseNot(inner)
            | T::CUnary { operand: inner, .. }
            | T::MemoryLoad { pointer: inner, .. }
            | T::Lambda { body: inner, .. }
            | T::Field { base: inner, .. }
            | T::ArrayIndex { base: inner, .. }
            | T::At {
                expression: inner, ..
            } => has(inner),
            T::Proposition(prop) => visit(Self::Proposition(prop)),
            T::Resource(subject) => visit(Self::Resource(subject)),
            T::Apply {
                function,
                arguments,
            }
            | T::MethodCall {
                receiver: function,
                arguments,
                ..
            } => has(function) || arguments.iter().any(has),
            T::AlgebraicConstructor { arguments, .. } => arguments.iter().any(has),
            T::Call { arguments, .. } => arguments.iter().any(has),
            T::SequenceLiteral(arguments) => arguments.iter().any(has),
            T::AlgebraicMatch { scrutinee, arms } => {
                has(scrutinee) || arms.iter().any(|arm| has(&arm.body))
            }
            T::ResourceCount(resource) => match resource.as_ref() {
                ResourceClause::Declared { arguments, .. } => arguments.iter().any(has),
                _ => false,
            },
            T::SequenceConcat(left, right)
            | T::Let {
                value: left,
                body: right,
                ..
            }
            | crate::surface::binary_contract_expression!(left, right) => has(left) || has(right),
            T::If {
                condition,
                then_branch,
                else_branch,
            } => {
                visit(Self::Proposition(condition))
                    || visit(Self::Term(then_branch))
                    || visit(Self::Term(else_branch))
            }
            T::RangeFold {
                start,
                end,
                initial,
                body,
                ..
            } => has(start) || has(end) || has(initial) || has(body),
            T::RegionResult(_)
            | T::RegionAllocation(_)
            | T::RegionParameter { .. }
            | T::RegionResource { .. }
            | T::IntegerLiteral(_)
            | T::ResourceField(_)
            | T::TypeValue(_)
            | T::AlgebraicVariable { .. }
            | T::Binding(_)
            | T::QualifiedC { .. }
            | T::ProgramExpression(_)
            | T::ProgramBinding(_)
            | T::ResourceWildcard => false,
        }
    }
}

fn search_expression(expression: &SyntaxTerm, search: ExpressionSearch<'_>) -> bool {
    match expression {
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. }
        | SyntaxTerm::RegionResource { .. } => return matches!(search, ExpressionSearch::At(_)),
        SyntaxTerm::Old(_) if matches!(search, ExpressionSearch::Old) => return true,
        SyntaxTerm::ResourceCount(_) if matches!(search, ExpressionSearch::Count) => return true,
        SyntaxTerm::At { selector, .. } if search.matches_selector(selector) => return true,
        _ => {}
    }
    AnalysisInput::Term(expression).any_child(|child| search_input(child, search))
}

fn search_input(input: AnalysisInput<'_>, search: ExpressionSearch<'_>) -> bool {
    match input {
        AnalysisInput::Term(term) => search_expression(term, search),
        AnalysisInput::Proposition(prop) => search_proposition(prop, search),
        AnalysisInput::Resource(subject) => search_resource_subject(subject, search),
    }
}

pub(in crate::surface) fn proposition_contains_resource_count(
    proposition: &SyntaxProposition,
) -> bool {
    search_proposition(proposition, ExpressionSearch::Count)
}

/// Whether `expression` reads a resource count.
pub(in crate::surface) fn expression_contains_resource_count(expression: &SyntaxTerm) -> bool {
    search_expression(expression, ExpressionSearch::Count)
}

/// Whether a proposition claims allocation liveness (`loadable(...)`),
/// directly or through a called predicate's body.
pub(in crate::surface) fn proposition_contains_liveness_claim(
    proposition: &SyntaxProposition,
    owned_bases: &[&ProgramExpression],
    predicate_environment: &PredicateEnvironment,
    visited_predicates: &mut BTreeSet<String>,
) -> bool {
    match proposition {
        SyntaxProposition::Value(expression) => {
            let mut calls = MemoryCalls {
                mode: MemoryScan::Conservative,
                names: Vec::new(),
                allow_predicates: false,
            };
            contract_expression_reads_memory(expression, &mut calls)
        }
        // Liveness of storage the body itself owns is stable under a borrow:
        // a live borrow over any of those bytes forbids freeing the
        // allocation. Liveness of anything else is not.
        SyntaxProposition::Loadable { segment } => {
            !owned_bases.iter().any(|base| **base == segment.base)
        }
        SyntaxProposition::ResourceViewable { resource } => match resource {
            ResourceSubject::Memory(segment) => {
                !owned_bases.iter().any(|base| **base == segment.base)
            }
            // A descriptor alone supplies no authority to keep its contents
            // live while a composite is lent out.
            _ => true,
        },
        SyntaxProposition::PredicateCall { name, .. } => {
            if !visited_predicates.insert(name.clone()) {
                return false;
            }
            predicate_environment.get(name).is_some_and(|definition| {
                let Some(body) = definition.body() else {
                    return true;
                };
                proposition_contains_liveness_claim(
                    body,
                    owned_bases,
                    predicate_environment,
                    visited_predicates,
                )
            })
        }
        SyntaxProposition::At { proposition, .. }
        | SyntaxProposition::Not(proposition)
        | SyntaxProposition::ForAll {
            body: proposition, ..
        }
        | SyntaxProposition::Exists {
            body: proposition, ..
        } => proposition_contains_liveness_claim(
            proposition,
            owned_bases,
            predicate_environment,
            visited_predicates,
        ),
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            proposition_contains_liveness_claim(
                left,
                owned_bases,
                predicate_environment,
                visited_predicates,
            ) || proposition_contains_liveness_claim(
                right,
                owned_bases,
                predicate_environment,
                visited_predicates,
            )
        }
        SyntaxProposition::RangeAll { body, .. } | SyntaxProposition::RangeAny { body, .. } => {
            proposition_contains_liveness_claim(
                body,
                owned_bases,
                predicate_environment,
                visited_predicates,
            )
        }
        SyntaxProposition::Comparison { .. }
        | SyntaxProposition::FloatClassification { .. }
        | SyntaxProposition::Separate { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Defined { .. }
        | SyntaxProposition::IsA { .. } => false,
    }
}

pub(in crate::surface) fn collect_resource_count_families(
    proposition: &SyntaxProposition,
    families: &mut BTreeSet<String>,
) {
    fn collect(input: AnalysisInput<'_>, families: &mut BTreeSet<String>) {
        if let AnalysisInput::Term(SyntaxTerm::ResourceCount(resource)) = input
            && let ResourceClause::Declared { name, .. } = resource.as_ref()
        {
            families.insert(name.clone());
        }
        input.for_each_child(|child| collect(child, families));
    }
    collect(AnalysisInput::Proposition(proposition), families);
}

/// The resource of every `count(...)` in `proposition`, and whether it stands
/// under a quantifier that reuses a name `is_outer` accepts.
pub(super) fn collect_resource_counts<'a>(
    proposition: &'a SyntaxProposition,
    is_outer: &dyn Fn(&SurfaceBinder) -> bool,
    counts: &mut Vec<(&'a ResourceClause, bool)>,
) {
    fn collect<'a>(
        input: AnalysisInput<'a>,
        shadowed: bool,
        is_outer: &dyn Fn(&SurfaceBinder) -> bool,
        counts: &mut Vec<(&'a ResourceClause, bool)>,
    ) {
        let mut shadowed = shadowed;
        match input {
            AnalysisInput::Term(SyntaxTerm::ResourceCount(resource)) => {
                counts.push((resource, shadowed));
            }
            AnalysisInput::Resource(subject) => {
                let Ok(()) = try_for_each_resource_input(subject, &mut |input| {
                    if let ResourceInput::Expression(argument) = input {
                        collect(AnalysisInput::Term(argument), shadowed, is_outer, counts);
                    }
                    Ok::<_, std::convert::Infallible>(())
                });
            }
            AnalysisInput::Proposition(
                SyntaxProposition::ForAll { name, .. }
                | SyntaxProposition::Exists { name, .. }
                | SyntaxProposition::RangeAll { item: name, .. }
                | SyntaxProposition::RangeAny { item: name, .. },
            )
            | AnalysisInput::Term(SyntaxTerm::Let { name, .. }) => shadowed |= is_outer(name),
            AnalysisInput::Term(SyntaxTerm::RangeFold {
                accumulator, item, ..
            }) => shadowed |= is_outer(accumulator) || is_outer(item),
            AnalysisInput::Term(SyntaxTerm::Lambda { parameters, .. }) => {
                shadowed |= parameters.iter().any(|(name, _)| is_outer(name));
            }
            AnalysisInput::Term(SyntaxTerm::AlgebraicMatch { arms, .. }) => {
                shadowed |= arms.iter().flat_map(|arm| &arm.bindings).any(is_outer);
            }
            _ => {}
        }
        input.for_each_child(|child| collect(child, shadowed, is_outer, counts));
    }
    let input = AnalysisInput::Proposition(proposition);
    collect(input, false, is_outer, counts);
}

pub(in crate::surface) fn collect_called_predicates(
    proposition: &SyntaxProposition,
    names: &mut BTreeSet<String>,
) {
    match proposition {
        SyntaxProposition::Value(expression) => {
            crate::surface::proof::fixed_state_proofs::conversion_conditions::walk_written_expressions(
                expression,
                &mut |term| {
                    if let SyntaxTerm::Proposition(body) = term {
                        collect_called_predicates(body, names);
                    }
                },
            );
        }
        SyntaxProposition::PredicateCall { name, .. } => {
            names.insert(name.clone());
        }
        SyntaxProposition::At { proposition, .. }
        | SyntaxProposition::Not(proposition)
        | SyntaxProposition::ForAll {
            body: proposition, ..
        }
        | SyntaxProposition::Exists {
            body: proposition, ..
        } => {
            collect_called_predicates(proposition, names);
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            collect_called_predicates(left, names);
            collect_called_predicates(right, names);
        }
        SyntaxProposition::RangeAll { body, .. } | SyntaxProposition::RangeAny { body, .. } => {
            collect_called_predicates(body, names);
        }
        SyntaxProposition::Comparison { .. }
        | SyntaxProposition::FloatClassification { .. }
        | SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Loadable { .. }
        | SyntaxProposition::Defined { .. }
        | SyntaxProposition::IsA { .. } => {}
    }
}

pub(in crate::surface) fn proposition_contains_old_expression(
    proposition: &SyntaxProposition,
) -> bool {
    search_proposition(proposition, ExpressionSearch::Old)
}

/// Whether the expression names a point of the body: an `at(...)` or a
/// call region's result, allocation, or parameter.
pub(in crate::surface) fn contains_at_expression(expression: &SyntaxTerm) -> bool {
    contains_at_expression_where(&|_| true, expression)
}

pub(in crate::surface) fn proposition_contains_at_expression(
    proposition: &SyntaxProposition,
) -> bool {
    proposition_contains_at_expression_where(&|_| true, proposition)
}

/// Whether the proposition names a point of the body other than its entry:
/// an `at(...)` at another point, or a call region's result, allocation, or
/// parameter. A requirement holds at the entry, so it may read entry state.
pub(in crate::surface) fn proposition_names_a_point_after_entry(
    proposition: &SyntaxProposition,
) -> bool {
    proposition_contains_at_expression_where(
        &|selector| {
            !matches!(
                selector,
                ProgramPointSelector::ProgramPoint(point)
                    if point.region == CodeRegionRef::Function
                        && point.kind == ProgramPointKind::Entry
            )
        },
        proposition,
    )
}

pub(in crate::surface) fn contains_at_expression_where(
    later: &dyn Fn(&ProgramPointSelector) -> bool,
    expression: &SyntaxTerm,
) -> bool {
    search_expression(expression, ExpressionSearch::At(later))
}

fn search_resource_subject(resource: &ResourceSubject, search: ExpressionSearch<'_>) -> bool {
    // Count queries only inspect terms outside resource subjects.
    if matches!(search, ExpressionSearch::Count) {
        return false;
    }
    let recur = |subject: &ResourceSubject| search_resource_subject(subject, search);
    let has = |term: &SyntaxTerm| search_expression(term, search);
    match resource {
        ResourceSubject::At { selector, resource } => {
            search.matches_selector(selector) || recur(resource)
        }
        ResourceSubject::Emp => false,
        ResourceSubject::Star(left, right) => recur(left) || recur(right),
        ResourceSubject::Footprint(_)
        | ResourceSubject::ParameterObject { .. }
        | ResourceSubject::RegionResource { .. } => {
            matches!(search, ExpressionSearch::At(_))
        }
        ResourceSubject::Parameter { .. }
        | ResourceSubject::Shadowed { .. }
        | ResourceSubject::Instance { .. }
        | ResourceSubject::Captured { .. } => false,
        ResourceSubject::Memory(_) => false,
        ResourceSubject::SavedMemory { base, start, end } => {
            [base, start].into_iter().chain(end.iter()).any(has)
        }
        ResourceSubject::Declared { arguments, .. } => arguments.iter().any(has),
        ResourceSubject::Authority(protected) => {
            crate::surface::authority_subject_arguments(protected)
                .iter()
                .any(has)
        }
    }
}

pub(in crate::surface) fn proposition_contains_at_expression_where(
    later: &dyn Fn(&ProgramPointSelector) -> bool,

    proposition: &SyntaxProposition,
) -> bool {
    search_proposition(proposition, ExpressionSearch::At(later))
}

fn search_proposition(proposition: &SyntaxProposition, search: ExpressionSearch<'_>) -> bool {
    if let SyntaxProposition::At { selector, .. } = proposition
        && search.matches_selector(selector)
    {
        return true;
    }
    AnalysisInput::Proposition(proposition).any_child(|child| search_input(child, search))
}

pub(in crate::surface) fn collect_click_function_calls(
    expression: &SyntaxTerm,
    calls: &mut BTreeSet<String>,
) {
    if deep_add_operands(expression).is_some() {
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            match expression {
                crate::surface::binary_contract_expression!(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxTerm::Negate(inner) | SyntaxTerm::BitwiseNot(inner) => pending.push(inner),
                expression => collect_click_function_calls_one(expression, calls),
            }
        }
        return;
    }
    collect_click_function_calls_one(expression, calls);
}

fn collect_click_function_calls_one(expression: &SyntaxTerm, calls: &mut BTreeSet<String>) {
    // A static type query needs lexical dependencies for substitution,
    // but evaluating the query does not call any function in its operand.
    if matches!(expression, SyntaxTerm::TypeOf(_)) {
        return;
    }
    if let Ok(Some(reduced)) = lambdas::reduce_head(expression) {
        collect_click_function_calls(&reduced, calls);
        return;
    }
    if let SyntaxTerm::Call { name, .. } = expression {
        calls.insert(name.clone());
    }
    AnalysisInput::Term(expression).for_each_child(|input| collect_input_calls(input, calls));
}

fn collect_input_calls(input: AnalysisInput<'_>, calls: &mut BTreeSet<String>) {
    match input {
        AnalysisInput::Term(term) => collect_click_function_calls(term, calls),
        AnalysisInput::Proposition(prop) => {
            collect_click_function_calls_in_proposition(prop, calls)
        }
        AnalysisInput::Resource(subject) => {
            collect_click_function_calls_in_resource_subject(subject, calls)
        }
    }
}

/// Every function or predicate application in the selected namespace, under a
/// connective or a binder, in a lambda, or in a resource subject's arguments.
pub(in crate::surface) fn collect_operation_calls<'a>(
    input: AnalysisInput<'a>,
    caller: &'a str,
    dependencies: &mut bounds::Dependencies<'a>,
) -> Result<(), ClickError> {
    crate::instrumentation::record_deterministic_work(1);
    match input {
        AnalysisInput::Term(SyntaxTerm::TypeOf(_)) if dependencies.functions_only() => {
            return Ok(());
        }
        AnalysisInput::Proposition(SyntaxProposition::PredicateCall { name, arguments })
        | AnalysisInput::Term(SyntaxTerm::Call { name, arguments }) => {
            dependencies.call(caller, name, arguments)?;
        }
        AnalysisInput::Proposition(SyntaxProposition::Loadable { segment }) => {
            for expression in segment_expressions(segment).into_iter().flatten() {
                collect_operation_calls(AnalysisInput::Term(expression), caller, dependencies)?;
            }
        }
        AnalysisInput::Resource(subject) => {
            try_for_each_resource_input(subject, &mut |input| {
                match input {
                    ResourceInput::Expression(argument) => {
                        collect_operation_calls(
                            AnalysisInput::Term(argument),
                            caller,
                            dependencies,
                        )?;
                    }
                    ResourceInput::Segment(segment) => {
                        for expression in segment_expressions(segment).into_iter().flatten() {
                            collect_operation_calls(
                                AnalysisInput::Term(expression),
                                caller,
                                dependencies,
                            )?;
                        }
                    }
                }
                Ok::<_, ClickError>(())
            })?;
        }
        _ => {}
    }
    input.try_for_each_child(|child| collect_operation_calls(child, caller, dependencies))
}

/// A predicate names the proposition its body states, and `reveal` equates
/// the two. A body that reaches its own predicate, as in
/// `predicate p(x: int32) { not p(x) }`, states no proposition, and its
/// equivalence can be contradictory. A predicate has no `decreases` measure
/// that could make such a cycle well founded, and a pure function cannot call
/// a predicate, so predicate bodies alone must be acyclic.
pub(in crate::surface) fn reject_predicate_cycles<'a>(
    definitions: impl Iterator<Item = &'a PredicateDefinition>,
    catalog: &'a bounds::Catalog,
) -> Result<bounds::Dependencies<'a>, ClickError> {
    let mut dependencies = bounds::Dependencies::predicates(catalog);
    let definitions = definitions.collect::<Vec<_>>();
    for definition in &definitions {
        dependencies.declare(definition.name(), definition.type_parameters());
    }
    for definition in definitions {
        if let Some(body) = definition.body() {
            collect_operation_calls(
                AnalysisInput::Proposition(body),
                definition.name(),
                &mut dependencies,
            )?;
        }
    }
    let callees = &dependencies.edges;
    // Discharge each predicate once every predicate it applies is discharged.
    let mut callers = BTreeMap::<&str, Vec<&str>>::new();
    let mut waiting = BTreeMap::new();
    let mut ready = Vec::new();
    for (name, names) in callees {
        let local = names.iter().filter(|callee| callees.contains_key(*callee));
        let mut count = 0usize;
        for callee in local {
            callers.entry(callee).or_default().push(name);
            count += 1;
        }
        if count == 0 {
            ready.push(*name);
        } else {
            waiting.insert(*name, count);
        }
    }
    while let Some(name) = ready.pop() {
        for caller in callers.get(name).into_iter().flatten() {
            crate::instrumentation::record_deterministic_work(1);
            let count = waiting.get_mut(caller).expect("a caller waits on a callee");
            *count -= 1;
            if *count == 0 {
                waiting.remove(caller);
                ready.push(caller);
            }
        }
    }
    // Each remaining predicate applies another remaining one, so following
    // them must come back to a predicate already seen.
    let Some(mut name) = waiting.keys().next().copied() else {
        return Ok(dependencies);
    };
    let mut path = Vec::new();
    let mut positions = BTreeMap::new();
    while !positions.contains_key(name) {
        positions.insert(name, path.len());
        path.push(name);
        name = callees[name]
            .iter()
            .find(|callee| waiting.contains_key(*callee))
            .expect("a remaining predicate applies a remaining one");
    }
    let cycle = &path[positions[name]..];
    crate::surface::enter_ambient_declaration(cycle[0]);
    Err(ClickError::new(format!(
        "recursive predicate `{}`: {} -> {}; a predicate body may not apply its own predicate, directly or through another. State a recursive property with a `Bool` function that declares `decreases`",
        cycle[0],
        cycle.join(" -> "),
        cycle[0],
    )))
}

pub(super) enum ResourceInput<'a> {
    Expression(&'a SyntaxTerm),
    Segment(&'a ContractSegment),
}

/// Visit the inputs of a resource subject in source order. A segment's
/// written bounds and lowered reads are distinct, so leave it intact.
pub(super) fn try_for_each_resource_input<'a, E>(
    subject: &'a ResourceSubject,
    visit: &mut impl FnMut(ResourceInput<'a>) -> Result<(), E>,
) -> Result<(), E> {
    match subject {
        ResourceSubject::At { resource, .. } => try_for_each_resource_input(resource, visit),
        ResourceSubject::Star(left, right) => {
            try_for_each_resource_input(left, visit)?;
            try_for_each_resource_input(right, visit)
        }
        ResourceSubject::Emp
        | ResourceSubject::Footprint(_)
        | ResourceSubject::ParameterObject { .. }
        | ResourceSubject::RegionResource { .. }
        | ResourceSubject::Parameter { .. }
        | ResourceSubject::Shadowed { .. }
        | ResourceSubject::Instance { .. }
        | ResourceSubject::Captured { .. } => Ok(()),
        ResourceSubject::Memory(segment) => visit(ResourceInput::Segment(segment)),
        ResourceSubject::SavedMemory { base, start, end } => [base, start]
            .into_iter()
            .chain(end.iter())
            .try_for_each(|arg| visit(ResourceInput::Expression(arg))),
        ResourceSubject::Declared { arguments, .. } => arguments
            .iter()
            .try_for_each(|arg| visit(ResourceInput::Expression(arg))),
        ResourceSubject::Authority(protected) => {
            crate::surface::authority_subject_arguments(protected)
                .iter()
                .try_for_each(|arg| visit(ResourceInput::Expression(arg)))
        }
    }
}

fn collect_click_function_calls_in_resource_subject(
    resource: &ResourceSubject,
    calls: &mut BTreeSet<String>,
) {
    let Ok(()) = try_for_each_resource_input(resource, &mut |input| {
        if let ResourceInput::Expression(argument) = input {
            collect_click_function_calls(argument, calls);
        }
        Ok::<_, std::convert::Infallible>(())
    });
}

pub(in crate::surface) fn collect_click_function_calls_in_proposition(
    proposition: &SyntaxProposition,
    calls: &mut BTreeSet<String>,
) {
    for proposition in super::proposition_leaves(proposition) {
        AnalysisInput::Proposition(proposition)
            .for_each_child(|input| collect_input_calls(input, calls));
    }
}

pub(super) fn validate_well_founded_click_recursion<'a>(
    definitions: impl Iterator<Item = &'a ClickFunctionDefinition>,
    function_calls: &BTreeMap<String, BTreeSet<String>>,
    algebraic_definitions: &[AlgebraicTypeDefinition],
) -> Result<(), ClickError> {
    let definitions = definitions
        .map(|definition| (definition.name(), definition))
        .collect::<BTreeMap<_, _>>();
    let recursive_functions = definitions
        .keys()
        .filter(|name| {
            function_calls.get(**name).is_some_and(|callees| {
                callees.iter().any(|callee| {
                    callee == **name
                        || click_function_reaches(
                            callee,
                            name,
                            function_calls,
                            &mut BTreeSet::new(),
                        )
                })
            })
        })
        .copied()
        .collect::<BTreeSet<_>>();
    let algebraic_definitions = algebraic_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect::<BTreeMap<_, _>>();

    let mut measures = BTreeMap::new();
    for (name, definition) in &definitions {
        let measure = click_function_decreases_parameter(definition)?;
        if recursive_functions.contains(name) && measure.is_none() {
            return Err(ClickError::new(format!(
                "recursive pure function `{name}` requires `decreases <parameter>`"
            )));
        }
        if let Some(measure) = measure {
            measures.insert((*name).to_string(), measure);
        }
    }

    for caller in &recursive_functions {
        RecursionValidator {
            caller,
            definitions: &definitions,
            function_calls,
            measures: &measures,
            algebraic_definitions: &algebraic_definitions,
        }
        .expression(
            definitions[caller]
                .body()
                .expect("a recursive function has a body"),
            &PathFacts {
                measure_in_scope: true,
                lower_bound: None,
                subterms: BinderMap::new(),
            },
        )?;
    }
    Ok(())
}

fn click_function_reaches(
    from: &str,
    target: &str,
    function_calls: &BTreeMap<String, BTreeSet<String>>,
    visited: &mut BTreeSet<String>,
) -> bool {
    if !visited.insert(from.to_string()) {
        return false;
    }
    function_calls.get(from).is_some_and(|callees| {
        callees.iter().any(|callee| {
            callee == target || click_function_reaches(callee, target, function_calls, visited)
        })
    })
}

#[derive(Clone, Debug)]
enum ClickRecursionMeasure {
    Int32 {
        parameter: String,
    },
    Algebraic {
        parameter: String,
        algebraic_type: AlgebraicTypeApplication,
    },
}

impl ClickRecursionMeasure {
    fn parameter(&self) -> &str {
        match self {
            Self::Int32 { parameter } | Self::Algebraic { parameter, .. } => parameter,
        }
    }
}

fn click_function_decreases_parameter(
    definition: &ClickFunctionDefinition,
) -> Result<Option<ClickRecursionMeasure>, ClickError> {
    let Some(measure) = definition.decreases() else {
        return Ok(None);
    };
    let Some(name) = contract_expression_variable(measure) else {
        return Err(ClickError::new(format!(
            "function `{}` requires `decreases` to name one int32 or algebraic datatype parameter",
            definition.name()
        )));
    };
    let Some(parameter) = definition
        .parameters()
        .iter()
        .find(|parameter| parameter.name() == name)
    else {
        return Err(ClickError::new(format!(
            "function `{}` decreases measure `{name}` is not a parameter",
            definition.name()
        )));
    };
    match parameter.click_type() {
        ClickType::Program(InterfaceType::Int32) => Ok(Some(ClickRecursionMeasure::Int32 {
            parameter: name.to_string(),
        })),
        ClickType::Algebraic(algebraic_type) => Ok(Some(ClickRecursionMeasure::Algebraic {
            parameter: name.to_string(),
            algebraic_type: algebraic_type.clone(),
        })),
        _ => Err(ClickError::new(format!(
            "function `{}` decreases measure `{name}` must be int32 or an algebraic datatype",
            definition.name()
        ))),
    }
}

fn contract_expression_variable(expression: &SyntaxTerm) -> Option<SurfaceBinder> {
    match expression {
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        ))
        | SyntaxTerm::ProgramBinding(name) => Some(name.into()),
        SyntaxTerm::AlgebraicVariable { name, .. } => Some(name.clone()),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Generated(id),
        )) => Some((*id).into()),
        _ => None,
    }
}

fn contract_expression_int32_constant(expression: &SyntaxTerm) -> Option<i64> {
    let expression = contract_expression_as_program_expression(expression)?;
    let word = expression.machine_word(crate::kernel::MachineIntegerType::Int32)?;
    Some(i64::from(word.written_input_view().written_word32()? as i32))
}

fn component_internal_call(
    caller: &str,
    callee: &str,
    function_calls: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    caller == callee || click_function_reaches(callee, caller, function_calls, &mut BTreeSet::new())
}

/// The written base and bounds of a range segment. The other forms name a
/// place, which applies no predicate.
fn segment_expressions(segment: &ContractSegment) -> Option<[&SyntaxTerm; 3]> {
    match &segment.surface {
        ContractSegmentSurface::Range { base, start, end }
        | ContractSegmentSurface::RecordRange {
            base, start, end, ..
        } => Some([base, start, end]),
        ContractSegmentSurface::Field { .. }
        | ContractSegmentSurface::FieldSpan { .. }
        | ContractSegmentSurface::Object(_)
        | ContractSegmentSurface::ObjectPlace { .. } => None,
    }
}

struct RecursionValidator<'a> {
    caller: &'a str,
    definitions: &'a BTreeMap<&'a str, &'a ClickFunctionDefinition>,
    function_calls: &'a BTreeMap<String, BTreeSet<String>>,
    measures: &'a BTreeMap<String, ClickRecursionMeasure>,
    algebraic_definitions: &'a BTreeMap<&'a str, &'a AlgebraicTypeDefinition>,
}

/// What the path from the function's body to an expression establishes.
#[derive(Clone)]
struct PathFacts {
    /// Whether the measure's spelling still names the parameter. Under a
    /// binder that reuses it, no condition on that name bounds the measure.
    measure_in_scope: bool,
    lower_bound: Option<i64>,
    /// Variables bound to fields structurally below the measure.
    subterms: BinderMap<ClickType>,
}

impl RecursionValidator<'_> {
    fn under_binders<'a>(
        &self,
        path: &PathFacts,
        binders: impl IntoIterator<Item = &'a SurfaceBinder>,
    ) -> PathFacts {
        let measure = self.measures.get(self.caller);
        let mut path = path.clone();
        for binder in binders {
            path.subterms.remove(binder);
            if measure.is_some_and(|measure| *binder == *measure.parameter()) {
                path.measure_in_scope = false;
                path.lower_bound = None;
            }
        }
        path
    }

    fn under_condition(
        &self,
        path: &PathFacts,
        condition: &SyntaxProposition,
        truth: bool,
    ) -> PathFacts {
        let mut path = path.clone();
        if let Some(measure) = self.measures.get(self.caller)
            && path.measure_in_scope
        {
            let measure = measure.parameter();
            add_condition_lower_bound(condition, truth, measure, &mut path.lower_bound);
        }
        path
    }

    fn edge(
        &self,
        callee: &str,
        arguments: &[SyntaxTerm],
        path: &PathFacts,
    ) -> Result<(), ClickError> {
        let caller = self.caller;
        if !component_internal_call(caller, callee, self.function_calls) {
            return Ok(());
        }
        let caller_measure = self
            .measures
            .get(caller)
            .expect("recursive callers have validated measures");
        let callee_measure = self.measures.get(callee).ok_or_else(|| {
            ClickError::new(format!(
                "recursive call `{caller}` -> `{callee}` requires `{callee}` to declare `decreases`"
            ))
        })?;
        let measure_index = self
            .definitions
            .get(callee)
            .and_then(|definition| {
                definition
                    .parameters()
                    .iter()
                    .position(|parameter| parameter.name() == callee_measure.parameter())
            })
            .ok_or_else(|| {
                ClickError::new(format!(
                    "internal error locating decreases parameter `{}` for `{callee}`",
                    callee_measure.parameter()
                ))
                .with_kind(ClickErrorKind::Internal)
            })?;
        let next = arguments.get(measure_index).ok_or_else(|| {
            ClickError::new(format!(
                "recursive call `{caller}` -> `{callee}` is missing its decreases argument"
            ))
        })?;
        let valid = match (caller_measure, callee_measure) {
            (
                ClickRecursionMeasure::Int32 {
                    parameter: caller_parameter,
                },
                ClickRecursionMeasure::Int32 { .. },
            ) => {
                let caller_lower = path.lower_bound;
                match next {
                    SyntaxTerm::Subtract(left, right)
                        if contract_expression_variable(left)
                            .is_some_and(|name| name == *caller_parameter) =>
                    {
                        let step = contract_expression_int32_constant(right);
                        step.is_some_and(|step| {
                            step > 0 && caller_lower.is_some_and(|lower| lower >= step)
                        })
                    }
                    _ => contract_expression_int32_constant(next).is_some_and(|next| {
                        next >= 0 && caller_lower.is_some_and(|lower| lower > next)
                    }),
                }
            }
            (
                ClickRecursionMeasure::Algebraic { .. },
                ClickRecursionMeasure::Algebraic {
                    algebraic_type: callee_type,
                    ..
                },
            ) => contract_expression_variable(next)
                .and_then(|name| path.subterms.get(&name))
                .is_some_and(|subterm_type| {
                    subterm_type == &ClickType::Algebraic(callee_type.clone())
                }),
            _ => false,
        };
        if !valid {
            let requirement = match caller_measure {
                ClickRecursionMeasure::Int32 { parameter } => format!(
                    "a nonnegative decreases measure strictly smaller than `{parameter}` on this path"
                ),
                ClickRecursionMeasure::Algebraic { parameter, .. } => format!(
                    "a recursive field structurally below `{parameter}` as its decreases argument"
                ),
            };
            return Err(ClickError::new(format!(
                "recursive call `{caller}` -> `{callee}` must pass {requirement}"
            )));
        }
        Ok(())
    }

    fn expression(&self, expression: &SyntaxTerm, path: &PathFacts) -> Result<(), ClickError> {
        match expression {
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                self.expression(scrutinee, path)?;
                // Parameter nodes retain their binder identity, whereas a match
                // or `let` binder that shadows the same spelling is a `Binding`.
                // Require that identity here so shadowing cannot turn a field of
                // an unrelated value into the root termination measure.
                let structural_scrutinee_type =
                    match (scrutinee.as_ref(), self.measures.get(self.caller)) {
                        (
                            SyntaxTerm::AlgebraicVariable {
                                name,
                                algebraic_type: actual_type,
                                ..
                            },
                            Some(ClickRecursionMeasure::Algebraic {
                                parameter,
                                algebraic_type,
                            }),
                        ) if path.measure_in_scope
                            && name == parameter
                            && actual_type == algebraic_type =>
                        {
                            Some(ClickType::Algebraic(algebraic_type.clone()))
                        }
                        _ => contract_expression_variable(scrutinee)
                            .and_then(|name| path.subterms.get(&name).cloned()),
                    };
                for arm in arms {
                    let mut arm_path = self.under_binders(path, &arm.bindings);
                    if let Some(ClickType::Algebraic(application)) = &structural_scrutinee_type {
                        let datatype = self
                            .algebraic_definitions
                            .get(application.name())
                            .expect("validated algebraic match has a declared datatype");
                        let variant = datatype
                            .variants()
                            .iter()
                            .find(|variant| variant.name() == arm.variant)
                            .expect("validated algebraic match has a declared variant");
                        for (binding, field) in arm.bindings.iter().zip(variant.fields()) {
                            let field_type = instantiate_field_type(datatype, application, field)?;
                            if matches!(field_type, ClickType::Algebraic(_)) {
                                arm_path.subterms.insert(binding.clone(), field_type);
                            }
                        }
                    }
                    self.expression(&arm.body, &arm_path)?;
                }
                Ok(())
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.proposition(condition, path)?;
                self.expression(then_branch, &self.under_condition(path, condition, true))?;
                self.expression(else_branch, &self.under_condition(path, condition, false))
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                self.expression(start, path)?;
                self.expression(end, path)?;
                self.expression(initial, path)?;
                // A fold binder that reuses the measure's spelling is a different
                // variable, so the body may not descend on it: `decreases n` with
                // a `|acc, n|` binder would otherwise accept `f(n - 1)` as a
                // descending edge while the parameter never changes.
                self.expression(body, &self.under_binders(path, [accumulator, item]))
            }
            SyntaxTerm::Let {
                name, value, body, ..
            } => {
                self.expression(value, path)?;
                self.expression(body, &self.under_binders(path, [name]))
            }
            // A parameter that reuses the measure's spelling is a different
            // variable, whatever argument the application gives it.
            SyntaxTerm::Lambda {
                parameters, body, ..
            } => {
                let parameters = parameters.iter().map(|(name, _)| name);
                self.expression(body, &self.under_binders(path, parameters))
            }
            // Resource terms are opaque here. Resource propositions below
            // inspect their subjects as part of the recursion check.
            SyntaxTerm::Resource(_) => Ok(()),
            _ => {
                self.children(AnalysisInput::Term(expression), path)?;
                if let SyntaxTerm::Call { name, arguments } = expression {
                    self.edge(name, arguments, path)?;
                }
                Ok(())
            }
        }
    }

    fn proposition(
        &self,
        proposition: &SyntaxProposition,
        path: &PathFacts,
    ) -> Result<(), ClickError> {
        match proposition {
            SyntaxProposition::Loadable { segment } => self.segment(segment, path),
            // A quantified variable that reuses the measure's spelling is a
            // different variable, as in the fold case above.
            SyntaxProposition::ForAll { name, body, .. }
            | SyntaxProposition::Exists { name, body, .. } => {
                self.proposition(body, &self.under_binders(path, [name]))
            }
            SyntaxProposition::RangeAll {
                start,
                end,
                item,
                body,
                ..
            }
            | SyntaxProposition::RangeAny {
                start,
                end,
                item,
                body,
                ..
            } => {
                self.expression(start, path)?;
                self.expression(end, path)?;
                self.proposition(body, &self.under_binders(path, [item]))
            }
            _ => self.children(AnalysisInput::Proposition(proposition), path),
        }
    }

    fn children(&self, input: AnalysisInput<'_>, path: &PathFacts) -> Result<(), ClickError> {
        input.try_for_each_child(|child| match child {
            AnalysisInput::Term(term) => self.expression(term, path),
            AnalysisInput::Proposition(prop) => self.proposition(prop, path),
            AnalysisInput::Resource(subject) => self.subject(subject, path),
        })
    }

    fn subject(&self, subject: &ResourceSubject, path: &PathFacts) -> Result<(), ClickError> {
        try_for_each_resource_input(subject, &mut |input| match input {
            ResourceInput::Expression(argument) => self.expression(argument, path),
            ResourceInput::Segment(segment) => self.segment(segment, path),
        })
    }

    fn segment(&self, segment: &ContractSegment, path: &PathFacts) -> Result<(), ClickError> {
        for expression in segment_expressions(segment).into_iter().flatten() {
            self.expression(expression, path)?;
        }
        Ok(())
    }
}

/// Raise `lower_bound` to what `proposition` having the value `truth` says
/// about the variable `measure`.
fn add_condition_lower_bound(
    proposition: &SyntaxProposition,
    truth: bool,
    measure: &str,
    lower_bound: &mut Option<i64>,
) {
    match proposition {
        SyntaxProposition::Not(body) => {
            add_condition_lower_bound(body, !truth, measure, lower_bound)
        }
        SyntaxProposition::And(left, right) if truth => {
            add_condition_lower_bound(left, true, measure, lower_bound);
            add_condition_lower_bound(right, true, measure, lower_bound);
        }
        SyntaxProposition::Or(left, right) if !truth => {
            add_condition_lower_bound(left, false, measure, lower_bound);
            add_condition_lower_bound(right, false, measure, lower_bound);
        }
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => {
            let (name, operator, constant) = if let (Some(name), Some(constant)) = (
                contract_expression_variable(left),
                contract_expression_int32_constant(right),
            ) {
                (name, *operator, constant)
            } else if let (Some(constant), Some(name)) = (
                contract_expression_int32_constant(left),
                contract_expression_variable(right),
            ) {
                let reversed = match operator {
                    ComparisonOperator::LessThan => ComparisonOperator::GreaterThan,
                    ComparisonOperator::LessEqual => ComparisonOperator::GreaterEqual,
                    ComparisonOperator::GreaterThan => ComparisonOperator::LessThan,
                    ComparisonOperator::GreaterEqual => ComparisonOperator::LessEqual,
                    operator => *operator,
                };
                (name, reversed, constant)
            } else {
                return;
            };
            let bound = match (operator, truth) {
                (ComparisonOperator::GreaterEqual, true)
                | (ComparisonOperator::LessThan, false) => Some(constant),
                (ComparisonOperator::GreaterThan, true)
                | (ComparisonOperator::LessEqual, false) => constant.checked_add(1),
                (ComparisonOperator::Equal, true) | (ComparisonOperator::NotEqual, false) => {
                    Some(constant)
                }
                _ => None,
            };
            if name == *measure {
                *lower_bound = (*lower_bound).max(bound);
            }
        }
        _ => {}
    }
}
