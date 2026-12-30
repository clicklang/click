//! A memory-reading pure function is indexed by the states of its direct
//! array or slice parameters. Every read in its body must use one of those states.
//! An address unpacked from an algebraic value has no state of its own.

use super::*;

/// Which memory state a name's reads use inside a function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReadState {
    /// The name carries no state, so nothing may be read through it.
    None,
    /// Every read form finds the name's own state.
    Carried,
    /// The name stands for an argument at a recorded state. Writing that
    /// argument in the name's place keeps its state for an index and for a
    /// function argument alone: a field read or a dereference through it
    /// reads current memory, and a `let` binds only its address.
    Recorded,
}

/// The memory access whose state is asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Access {
    /// `p[i]`, or `p` passed for a parameter that carries a state.
    Element,
    /// Every other read: `p->x`, `*p`, or one of a resolved C expression.
    Other,
}

pub(super) fn validate_read_sources(
    definition: &ClickFunctionDefinition,
    functions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ClickError> {
    let Some(body) = definition.body() else {
        return Ok(());
    };
    let mut bindings = definition
        .parameters()
        .iter()
        .map(|parameter| {
            let state = if parameter_carries_click_memory_state(parameter) {
                ReadState::Carried
            } else {
                ReadState::None
            };
            (parameter.name().to_string(), state)
        })
        .collect();
    let callees = Callees {
        definition: &|name| functions.get(name).copied(),
        independent: &|name| independent.contains(name),
        predicates: None,
        theorem_clause: false,
    };
    check_expression(body, &mut bindings, &callees).map_err(|()| {
        ClickError::new(format!(
            "pure function `{}` reads memory through a pointer not carried by its array parameter",
            definition.name()
        ))
        .with_kind(ClickErrorKind::Type)
    })
}

/// Whether writing each argument in its parameter's place keeps every read of
/// the body at that argument's state. `recorded` says, for each parameter in
/// order, that its argument names a state other than the current one.
///
/// `validate_read_sources` admitted the body, so each read already goes
/// through a parameter; this asks only whether substitution keeps its state.
pub(in crate::surface) fn reads_keep_recorded_arguments(
    definition: &ClickFunctionDefinition,
    recorded: &[bool],
    functions: &ClickFunctionEnvironment,
) -> bool {
    let Some(body) = definition.body() else {
        return true;
    };
    let mut bindings = definition
        .parameters()
        .iter()
        .zip(recorded)
        .map(|(parameter, recorded)| {
            let state = if !parameter_carries_click_memory_state(parameter) {
                ReadState::None
            } else if !recorded {
                ReadState::Carried
            } else if parameter_is_click_array_ref(parameter) {
                ReadState::Recorded
            } else {
                // A slice argument is bound by a `let`, which keeps no state.
                ReadState::None
            };
            (parameter.name().to_string(), state)
        })
        .collect();
    let callees = Callees {
        definition: &|name| functions.get(name),
        independent: &|name| functions.is_memory_independent(name),
        predicates: None,
        theorem_clause: false,
    };
    check_expression(body, &mut bindings, &callees).is_ok()
}

/// Whether a theorem's clause reads each array parameter at the state its
/// argument names, when the arguments name different states. `is_recorded`
/// says which parameters stand for an array of an earlier state.
pub(in crate::surface) fn clause_keeps_recorded_arguments(
    clause: &SyntaxProposition,
    theorem: &TheoremDefinition,
    is_recorded: impl Fn(&str) -> bool,
    spec_definitions: SpecDefinitions<'_>,
) -> bool {
    let mut bindings = theorem
        .parameters()
        .iter()
        .map(|parameter| {
            let state = if !parameter_carries_click_memory_state(parameter) {
                ReadState::None
            } else if is_recorded(parameter.name()) {
                ReadState::Recorded
            } else {
                ReadState::Carried
            };
            (parameter.name().to_string(), state)
        })
        .collect();
    let functions = spec_definitions.functions;
    let callees = Callees {
        definition: &|name| functions.get(name),
        independent: &|name| functions.is_memory_independent(name),
        predicates: Some(PredicateCallees {
            definitions: &spec_definitions.predicates.definitions,
            beyond: spec_definitions.predicates_reading_whole_state(),
        }),
        theorem_clause: true,
    };
    check_proposition(clause, &mut bindings, &callees).is_ok()
}

/// Whether an array argument reads its array at a state it names, `old(p)`
/// or `at(point, p)`, rather than at the state the application is read in.
/// A pointer loaded from memory is read at the application's own state,
/// whatever state held the pointer.
pub(in crate::surface) fn argument_names_recorded_state(argument: &SyntaxTerm) -> bool {
    match argument {
        SyntaxTerm::Old(_) | SyntaxTerm::At { .. } => true,
        SyntaxTerm::Add(base, _) | SyntaxTerm::Subtract(base, _) => {
            argument_names_recorded_state(base)
        }
        SyntaxTerm::Field { .. } | SyntaxTerm::Index(..) | SyntaxTerm::ArrayIndex { .. } => false,
        other => contains_state_selector(other),
    }
}

/// The declared functions a body's calls name.
struct Callees<'a> {
    definition: &'a dyn Fn(&str) -> Option<&'a ClickFunctionDefinition>,
    independent: &'a dyn Fn(&str) -> bool,
    /// The predicates a predicate's body or a theorem's clause may apply. A
    /// pure function's body applies none.
    predicates: Option<PredicateCallees<'a>>,
    /// This is a theorem's clause, whose parameters may stand for arrays of
    /// different states.
    theorem_clause: bool,
}

struct PredicateCallees<'a> {
    definitions: &'a BTreeMap<String, PredicateDefinition>,
    /// The predicates found to read beyond their parameters so far.
    beyond: &'a BTreeSet<String>,
}

/// The predicates whose bodies read memory that no array or slice parameter
/// carries: through a loaded pointer, a cast address or a C object. The
/// version of the arguments' own blocks does not cover what such a body
/// reads. A predicate that applies one of them is one too.
///
/// Reads each body once for each predicate it finds to be one and once more
/// for its callers, following the applications rather than the definitions'
/// order.
pub(in crate::surface) fn predicates_reading_whole_state(
    definitions: &BTreeMap<String, PredicateDefinition>,
    functions: &ClickFunctionEnvironment,
) -> BTreeSet<String> {
    let mut callers = BTreeMap::<String, Vec<&str>>::new();
    for definition in definitions.values() {
        let mut called = BTreeSet::new();
        if let Some(body) = definition.body() {
            collect_called_predicates(body, &mut called);
        }
        for name in called {
            callers
                .entry(predicate_declaration_name(definitions, &name).to_owned())
                .or_default()
                .push(definition.name());
        }
    }
    let mut beyond = BTreeSet::new();
    let mut pending = definitions.keys().map(String::as_str).collect::<Vec<_>>();
    while let Some(name) = pending.pop() {
        if beyond.contains(name) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        let definition = &definitions[name];
        let mut bindings = definition
            .parameters()
            .iter()
            .map(|parameter| {
                let state = if parameter_carries_click_memory_state(parameter) {
                    ReadState::Carried
                } else {
                    ReadState::None
                };
                (parameter.name().to_string(), state)
            })
            .collect();
        let callees = Callees {
            definition: &|name| functions.get(name),
            independent: &|name| functions.is_memory_independent(name),
            predicates: Some(PredicateCallees {
                definitions,
                beyond: &beyond,
            }),
            theorem_clause: false,
        };
        // An abstract member can be supplied by a state-reading predicate.
        // Enclosing definitions must preserve its observation point.
        if definition
            .body()
            .is_none_or(|body| check_proposition(body, &mut bindings, &callees).is_err())
        {
            beyond.insert(name.to_owned());
            pending.extend(callers.get(name).into_iter().flatten().copied());
        }
    }
    beyond
}

/// A resource subject inside a predicate. `observed` asks also that the
/// memory it names be some parameter's.
fn check_subject(
    subject: &ResourceSubject,
    observed: bool,
    bindings: &mut BinderMap<ReadState>,
    callees: &Callees<'_>,
) -> Result<(), ()> {
    if callees.predicates.is_none() {
        return Err(());
    }
    match subject {
        ResourceSubject::Memory(segment) => {
            check_segment(segment, observed && !callees.theorem_clause, bindings)
        }
        ResourceSubject::Star(left, right) => {
            check_subject(left, observed, bindings, callees)?;
            check_subject(right, observed, bindings, callees)
        }
        ResourceSubject::Emp => Ok(()),
        // A descriptor bound at the application reads nothing here.
        ResourceSubject::Parameter { .. } | ResourceSubject::Captured { .. }
            if callees.theorem_clause =>
        {
            Ok(())
        }
        // What a declared resource covers can depend on memory its own body
        // reads through a loaded pointer.
        _ => Err(()),
    }
}

fn check_segment(
    segment: &ContractSegment,
    observed: bool,
    bindings: &BinderMap<ReadState>,
) -> Result<(), ()> {
    if observed && program_pointer_state(&segment.base, bindings) != ReadState::Carried {
        return Err(());
    }
    [&segment.base, &segment.start, &segment.end]
        .into_iter()
        .try_for_each(|part| check_program_expression(part, bindings))
}

/// Whether `access` through `expression` reads the state its root carries.
fn pointer_has_state(
    expression: &SyntaxTerm,
    access: Access,
    bindings: &BinderMap<ReadState>,
) -> bool {
    pointer_state(expression, bindings).admits(expression, access, bindings)
}

impl ReadState {
    fn admits(
        self,
        expression: &SyntaxTerm,
        access: Access,
        bindings: &BinderMap<ReadState>,
    ) -> bool {
        match self {
            Self::None => false,
            Self::Carried => true,
            Self::Recorded => {
                access == Access::Element && element_steps_from_name(expression, bindings)
            }
        }
    }

    /// The state both of two alternatives have.
    fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, _) | (_, Self::None) => Self::None,
            (Self::Carried, Self::Carried) => Self::Carried,
            _ => Self::Recorded,
        }
    }
}

/// A name, or whole-element steps from one: the forms an array reference
/// keeps its state through.
fn element_steps_from_name(expression: &SyntaxTerm, bindings: &BinderMap<ReadState>) -> bool {
    match expression {
        SyntaxTerm::Add(base, _) | SyntaxTerm::Subtract(base, _) => {
            element_steps_from_name(base, bindings)
        }
        _ => names_a_binding(expression, bindings),
    }
}

fn names_a_binding(expression: &SyntaxTerm, bindings: &BinderMap<ReadState>) -> bool {
    match expression {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            bindings.get(name).is_some()
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
            name.named_in(bindings).is_some()
        }
        _ => false,
    }
}

fn pointer_state(expression: &SyntaxTerm, bindings: &BinderMap<ReadState>) -> ReadState {
    match expression {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            bindings.get(name).copied().unwrap_or(ReadState::None)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
            name.named_in(bindings).copied().unwrap_or(ReadState::None)
        }
        SyntaxTerm::CUnary { operand, op } => {
            if matches!(
                op,
                CUnaryOp::Cast(_) | CUnaryOp::PointerOffsetBytes(_) | CUnaryOp::Subobject { .. }
            ) {
                pointer_state(operand, bindings)
            } else {
                ReadState::None
            }
        }
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => pointer_state(inner, bindings),
        SyntaxTerm::Add(base, _) | SyntaxTerm::Subtract(base, _) => pointer_state(base, bindings),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => pointer_state(then_branch, bindings).and(pointer_state(else_branch, bindings)),
        SyntaxTerm::Call { name, arguments }
            if (generic_instance_source_name(name) == crate::surface::RUST_SLICE_AS_PTR
                || generic_instance_source_name(name) == crate::surface::RUST_STR_AS_PTR)
                && arguments.len() == 1 =>
        {
            pointer_state(&arguments[0], bindings)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Cast { expression, .. })
        | SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
            pointer: expression,
            ..
        })
        | SyntaxTerm::ProgramExpression(ProgramExpression::Subobject {
            pointer: expression,
            ..
        })
        | SyntaxTerm::ProgramExpression(ProgramExpression::SliceData(expression)) => {
            program_pointer_state(expression, bindings)
        }
        SyntaxTerm::ProgramExpression(expression @ ProgramExpression::AddressOf(_)) => {
            program_pointer_state(expression, bindings)
        }
        _ => ReadState::None,
    }
}

fn program_pointer_state(
    expression: &ProgramExpression,
    bindings: &BinderMap<ReadState>,
) -> ReadState {
    match expression {
        ProgramExpression::Variable(name) => {
            name.named_in(bindings).copied().unwrap_or(ReadState::None)
        }
        ProgramExpression::Cast { expression, .. }
        | ProgramExpression::PointerOffsetBytes {
            pointer: expression,
            ..
        }
        | ProgramExpression::Subobject {
            pointer: expression,
            ..
        }
        | ProgramExpression::SliceData(expression) => program_pointer_state(expression, bindings),
        ProgramExpression::AddressOf(place) => match place.as_ref() {
            ProgramExpression::Index(base, _) => program_pointer_state(base, bindings),
            _ => ReadState::None,
        },
        // A loaded pointer, `v[0]` like `*v`, points where no name says.
        _ => ReadState::None,
    }
}

fn check_program_expression(
    expression: &ProgramExpression,
    bindings: &BinderMap<ReadState>,
) -> Result<(), ()> {
    match expression {
        ProgramExpression::Load(pointer) | ProgramExpression::TypedLoad { pointer, .. } => {
            if program_pointer_state(pointer, bindings) != ReadState::Carried {
                return Err(());
            }
            check_program_expression(pointer, bindings)
        }
        ProgramExpression::Index(base, index) => {
            if program_pointer_state(base, bindings) != ReadState::Carried {
                return Err(());
            }
            check_program_expression(base, bindings)?;
            check_program_expression(index, bindings)
        }
        // An element's address reads no element.
        ProgramExpression::AddressOf(place)
            if let ProgramExpression::Index(base, index) = place.as_ref() =>
        {
            check_program_expression(base, bindings)?;
            check_program_expression(index, bindings)
        }
        ProgramExpression::Cast {
            expression: operand,
            ..
        }
        | ProgramExpression::PointerOffsetBytes {
            pointer: operand, ..
        }
        | ProgramExpression::Subobject {
            pointer: operand, ..
        }
        | ProgramExpression::AddressOf(operand)
        | ProgramExpression::SliceData(operand)
        | ProgramExpression::SliceLength(operand) => check_program_expression(operand, bindings),
        _ if program_expression_reads_no_memory(expression) => Ok(()),
        _ => Err(()),
    }
}

fn restore(bindings: &mut BinderMap<ReadState>, name: &SurfaceBinder, previous: Option<ReadState>) {
    if let Some(value) = previous {
        bindings.insert(name, value);
    } else {
        bindings.remove(name);
    }
}

fn check_resource_count(
    resource: &ResourceClause,
    bindings: &mut BinderMap<ReadState>,
    callees: &Callees<'_>,
) -> Result<(), ()> {
    let ResourceClause::Declared {
        arguments,
        resource_type_arguments,
        ..
    } = resource
    else {
        return Err(());
    };
    for argument in arguments {
        check_expression(argument, bindings, callees)?;
    }
    for argument in resource_type_arguments {
        check_resource_count(argument, bindings, callees)?;
    }
    Ok(())
}

fn check_expression(
    expression: &SyntaxTerm,
    bindings: &mut BinderMap<ReadState>,
    callees: &Callees<'_>,
) -> Result<(), ()> {
    let check = |expression: &SyntaxTerm, bindings: &mut BinderMap<ReadState>| {
        check_expression(expression, bindings, callees)
    };
    match expression {
        SyntaxTerm::Index(base, index) => {
            if !pointer_has_state(base, Access::Element, bindings) {
                return Err(());
            }
            check(base, bindings)?;
            check(index, bindings)?;
        }
        SyntaxTerm::ArrayIndex { base, indexes, .. } => {
            if !pointer_has_state(base, Access::Other, bindings) {
                return Err(());
            }
            check(base, bindings)?;
            for index in indexes {
                check(index, bindings)?;
            }
        }
        SyntaxTerm::MemoryLoad { pointer, .. } => {
            if !pointer_has_state(pointer, Access::Other, bindings) {
                return Err(());
            }
            check(pointer, bindings)?;
        }
        SyntaxTerm::CUnary { operand, op } => {
            if matches!(op, CUnaryOp::Load | CUnaryOp::TypedLoad(_))
                && !pointer_has_state(operand, Access::Other, bindings)
            {
                return Err(());
            }
            if matches!(op, CUnaryOp::AddressOf { .. }) {
                match operand.as_ref() {
                    SyntaxTerm::Index(base, index) => {
                        check(base, bindings)?;
                        check(index, bindings)?;
                    }
                    SyntaxTerm::Field { base, .. } => check(base, bindings)?,
                    other => check(other, bindings)?,
                }
            } else {
                check(operand, bindings)?;
            }
        }
        SyntaxTerm::Field { base, .. } => {
            if !pointer_has_state(base, Access::Other, bindings) {
                return Err(());
            }
            check(base, bindings)?;
        }
        SyntaxTerm::Call { name, arguments } => {
            if !(callees.independent)(generic_instance_source_name(name))
                && let Some(callee) = (callees.definition)(generic_instance_source_name(name))
            {
                for (parameter, argument) in callee.parameters().iter().zip(arguments) {
                    if parameter_carries_click_memory_state(parameter)
                        && !pointer_has_state(argument, Access::Element, bindings)
                    {
                        return Err(());
                    }
                }
            }
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            check(scrutinee, bindings)?;
            for arm in arms {
                let mut previous = Vec::new();
                for name in &arm.bindings {
                    previous.push((name, bindings.insert(name.clone(), ReadState::None)));
                }
                let result = check(&arm.body, bindings);
                for (name, value) in previous.into_iter().rev() {
                    restore(bindings, name, value);
                }
                result?;
            }
        }
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            check(value, bindings)?;
            let origin = match pointer_state(value, bindings) {
                // Substitution carries an argument through a plain alias
                // and binds any other pointer by its address. A theorem's
                // clause has its parameters bound, not substituted, so an
                // alias there is an address too.
                ReadState::Recorded
                    if callees.theorem_clause
                        || click_type.is_some()
                        || !names_a_binding(value, bindings) =>
                {
                    ReadState::None
                }
                state => state,
            };
            let previous = bindings.insert(name.clone(), origin);
            let result = check(body, bindings);
            restore(bindings, name, previous);
            result?;
        }
        SyntaxTerm::Lambda {
            parameters, body, ..
        } => {
            let mut previous = Vec::new();
            for (name, _) in parameters {
                previous.push((name, bindings.insert(name.clone(), ReadState::None)));
            }
            let result = check(body, bindings);
            for (name, value) in previous.into_iter().rev() {
                restore(bindings, name, value);
            }
            result?;
        }
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            for value in [start, end, initial] {
                check(value, bindings)?;
            }
            let old_accumulator = bindings.insert(accumulator.clone(), ReadState::None);
            let old_item = bindings.insert(item.clone(), ReadState::None);
            let result = check(body, bindings);
            restore(bindings, item, old_item);
            restore(bindings, accumulator, old_accumulator);
            result?;
        }
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            check_proposition(condition, bindings, callees)?;
            check(then_branch, bindings)?;
            check(else_branch, bindings)?;
        }
        SyntaxTerm::Proposition(proposition) => {
            check_proposition(proposition, bindings, callees)?;
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            check(function, bindings)?;
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::MethodCall {
            receiver,
            arguments,
            ..
        } => {
            check(receiver, bindings)?;
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::AlgebraicConstructor { arguments, .. }
        | SyntaxTerm::SequenceLiteral(arguments) => {
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::MachineContext(_, inner)
        | SyntaxTerm::IntegerContext(inner)
        | SyntaxTerm::Negate(inner)
        | SyntaxTerm::BitwiseNot(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Package { operand: inner, .. }
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => check(inner, bindings)?,
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right)
        | SyntaxTerm::Divide(left, right)
        | SyntaxTerm::Remainder(left, right)
        | SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::RustShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::RustShiftRight(left, right)
        | SyntaxTerm::BitwiseAnd(left, right)
        | SyntaxTerm::BitwiseOr(left, right)
        | SyntaxTerm::BitwiseXor(left, right)
        | SyntaxTerm::SequenceConcat(left, right) => {
            check(left, bindings)?;
            check(right, bindings)?;
        }
        SyntaxTerm::ProgramExpression(value) => {
            check_program_expression(value, bindings)?;
        }
        SyntaxTerm::ResourceCount(resource) => {
            check_resource_count(resource, bindings, callees)?;
        }
        SyntaxTerm::QualifiedC { .. }
        | SyntaxTerm::ResourceField(_)
        | SyntaxTerm::Resource(_)
        | SyntaxTerm::ResourceWildcard
        | SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. }
        | SyntaxTerm::RegionResource { .. } => return Err(()),
        SyntaxTerm::TypeValue(_)
        | SyntaxTerm::TypeOf(_)
        | SyntaxTerm::IntegerLiteral(_)
        | SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::Binding(_)
        | SyntaxTerm::ProgramBinding(_) => {}
    }
    Ok(())
}

fn check_proposition(
    proposition: &SyntaxProposition,
    bindings: &mut BinderMap<ReadState>,
    callees: &Callees<'_>,
) -> Result<(), ()> {
    let check = |expression: &SyntaxTerm, bindings: &mut BinderMap<ReadState>| {
        check_expression(expression, bindings, callees)
    };
    match proposition {
        SyntaxProposition::Value(value) => check(value, bindings)?,
        SyntaxProposition::Comparison { left, right, .. } => {
            check(left, bindings)?;
            check(right, bindings)?;
        }
        SyntaxProposition::FloatClassification { expression, .. }
        | SyntaxProposition::Defined { expression }
        | SyntaxProposition::IsA {
            pointer: expression,
            ..
        } => check(expression, bindings)?,
        SyntaxProposition::PredicateCall { name, arguments } if name == "ieee_eq" => {
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            let predicates = callees.predicates.as_ref().ok_or(())?;
            let name = predicate_declaration_name(predicates.definitions, name);
            let callee = predicates.definitions.get(name).ok_or(())?;
            if predicates.beyond.contains(name) {
                return Err(());
            }
            for (parameter, argument) in callee.parameters().iter().zip(arguments) {
                if parameter_carries_click_memory_state(parameter)
                    && !pointer_has_state(argument, Access::Element, bindings)
                {
                    return Err(());
                }
                check(argument, bindings)?;
            }
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            check_proposition(left, bindings, callees)?;
            check_proposition(right, bindings, callees)?;
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::At {
            proposition: body, ..
        } => {
            check_proposition(body, bindings, callees)?;
        }
        SyntaxProposition::ForAll { name, body, .. }
        | SyntaxProposition::Exists { name, body, .. } => {
            let previous = bindings.insert(name.clone(), ReadState::None);
            let result = check_proposition(body, bindings, callees);
            restore(bindings, name, previous);
            result?;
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
            check(start, bindings)?;
            check(end, bindings)?;
            let previous = bindings.insert(item.clone(), ReadState::None);
            let result = check_proposition(body, bindings, callees);
            restore(bindings, item, previous);
            result?;
        }
        // A segment names addresses, and its bounds are read like any value.
        SyntaxProposition::Separate { left, right }
        | SyntaxProposition::Contains {
            parent: left,
            child: right,
        } => {
            check_subject(left, false, bindings, callees)?;
            check_subject(right, false, bindings, callees)?;
        }
        SyntaxProposition::ResourceViewable { resource } => {
            check_subject(resource, true, bindings, callees)?;
        }
        SyntaxProposition::Loadable { segment } => {
            callees.predicates.as_ref().ok_or(())?;
            check_segment(segment, !callees.theorem_clause, bindings)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/validation/function_memory.rs");
}
