//! What a generic function's contract may say about a value at two program
//! points.
//!
//! A value of an unbounded `T` can own memory: at `T = Box<u32>`, `v == old(v)`
//! also says the `u32` behind `v` is unchanged. The generic body sees an opaque
//! `v`, which it can keep unchanged only while it holds `T(v)`
//! (`design/abstract-types.md`, "Values that own memory, and `==`"). A
//! quantified `v` is any value, so a clause may read it at another point only
//! after a premise says which value of the entry state it came from, as in
//! `o == Option<T>::Some(v) implies result == old(v)`. The origin is a
//! by-value parameter, an `old` place, or a `result` another clause equates
//! to one of these; a `result` alone may be a value the call made.
use crate::kernel::{BindingName, ProgramExpression};
use crate::surface::lowering::{
    collect_click_proposition_referenced_bindings, collect_contract_expression_referenced_bindings,
};
use crate::surface::validation::AnalysisInput;
use crate::surface::{
    ClickType, ComparisonOperator, Ensure, EnsureClause, FunctionParameter, InterfaceType,
    SyntaxProposition, SyntaxTerm,
};
use std::collections::BTreeSet;

struct Clause<'a> {
    /// The names whose value the function took from its entry state.
    origins: &'a BTreeSet<BindingName>,
    /// The names a term may read at another point.
    known: BTreeSet<BindingName>,
    /// The quantified values with no stated origin.
    unknown: BTreeSet<BindingName>,
}

/// Whether one of `ensures` reads a quantified value at a program point
/// without saying where the value comes from.
pub(super) fn reads_value_of_unknown_origin(
    ensures: &[EnsureClause],
    by_value: &BTreeSet<BindingName>,
    names: &BTreeSet<BindingName>,
) -> bool {
    let result = BindingName::from("result");
    let mut origins = by_value.clone();
    if ensures.iter().any(|clause| match clause.ensure() {
        Ensure::Proposition(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        }) => [(left, right), (right, left)]
            .into_iter()
            .any(|(side, value)| {
                sole_name(side).as_ref() == Some(&result) && is_entry_value(value, by_value, names)
            }),
        _ => false,
    }) {
        origins.insert(result);
    }
    ensures.iter().any(|clause| {
        let Ensure::Proposition(proposition) = clause.ensure() else {
            return false;
        };
        Clause {
            origins: &origins,
            known: names.clone(),
            unknown: BTreeSet::new(),
        }
        .reads_unknown(AnalysisInput::Proposition(proposition))
    })
}

/// The first parameter of a generic predicate that `body` reads at a program
/// point although its value may be, or hold, a value of a type parameter. A
/// contract calls the predicate without showing that read, so its declaration
/// refuses it. A pointer's cells are read as cells, whose value a proof has to
/// show unchanged.
pub(super) fn parameter_read_at_a_point<'a>(
    parameters: &'a [FunctionParameter],
    body: &SyntaxProposition,
) -> Option<&'a str> {
    parameters.iter().find_map(|parameter| {
        let name = parameter.name();
        let mut clause = Clause {
            origins: &BTreeSet::new(),
            known: parameters
                .iter()
                .map(|parameter| BindingName::from(parameter.name()))
                .collect(),
            unknown: BTreeSet::from([BindingName::from(name)]),
        };
        clause.known.remove(&BindingName::from(name));
        (holds_type_parameter(parameter.click_type())
            && clause.reads_unknown(AnalysisInput::Proposition(body)))
        .then_some(name)
    })
}

/// Whether a value of `click_type` is, or holds, a value of a type parameter.
fn holds_type_parameter(click_type: &ClickType) -> bool {
    match click_type {
        ClickType::Parameter(_) | ClickType::Program(InterfaceType::Parameter(_)) => true,
        ClickType::Algebraic(algebraic) => algebraic.arguments().iter().any(holds_type_parameter),
        _ => false,
    }
}

/// A scalar owns nothing, so it is one value at every point.
fn is_scalar(click_type: &ClickType) -> bool {
    use InterfaceType as I;
    match click_type {
        ClickType::Integer => true,
        ClickType::Program(ty) => matches!(
            ty,
            I::Bool
                | I::Char(_)
                | I::Int8
                | I::Int16
                | I::Int32
                | I::Int64(_)
                | I::UInt8
                | I::UInt16
                | I::UInt32
                | I::UInt64(_)
        ),
        _ => false,
    }
}

/// The one name `term` is, if it is a name alone.
fn sole_name(term: &SyntaxTerm) -> Option<BindingName> {
    let name_alone = match term {
        SyntaxTerm::ProgramExpression(value) => matches!(value, ProgramExpression::Variable(_)),
        _ => matches!(
            term,
            SyntaxTerm::Binding(_)
                | SyntaxTerm::ProgramBinding(_)
                | SyntaxTerm::AlgebraicVariable { .. }
        ),
    };
    if !name_alone {
        return None;
    }
    let mut names = BTreeSet::new();
    collect_contract_expression_referenced_bindings(term, &mut names);
    (names.len() == 1).then(|| names.pop_first()).flatten()
}

/// Whether `term` is a value the function took from its entry state: one of
/// `origins`, or a place read there.
fn is_entry_value(
    term: &SyntaxTerm,
    origins: &BTreeSet<BindingName>,
    known: &BTreeSet<BindingName>,
) -> bool {
    if let SyntaxTerm::Old(place) = term {
        let mut names = BTreeSet::new();
        collect_contract_expression_referenced_bindings(place, &mut names);
        return names.is_subset(known);
    }
    sole_name(term).is_some_and(|name| origins.contains(&name) && known.contains(&name))
}

impl Clause<'_> {
    fn reads_unknown(&mut self, input: AnalysisInput<'_>) -> bool {
        use SyntaxProposition as P;
        let mut names = BTreeSet::<BindingName>::new();
        match input {
            AnalysisInput::Proposition(
                P::ForAll {
                    click_type,
                    name,
                    body,
                    ..
                }
                | P::Exists {
                    click_type,
                    name,
                    body,
                    ..
                },
            ) => {
                let outer = (self.known.clone(), self.unknown.clone());
                let name = name.kernel_name();
                if is_scalar(click_type) {
                    self.unknown.remove(&name);
                    self.known.insert(name);
                } else {
                    self.known.remove(&name);
                    self.unknown.insert(name);
                }
                let found = self.reads_unknown(AnalysisInput::Proposition(body));
                (self.known, self.unknown) = outer;
                return found;
            }
            AnalysisInput::Proposition(P::Implies(premise, conclusion)) => {
                if self.reads_unknown(AnalysisInput::Proposition(premise)) {
                    return true;
                }
                let outer = (self.known.clone(), self.unknown.clone());
                self.state_origins(premise);
                let found = self.reads_unknown(AnalysisInput::Proposition(conclusion));
                (self.known, self.unknown) = outer;
                return found;
            }
            AnalysisInput::Term(term @ (SyntaxTerm::Old(_) | SyntaxTerm::At { .. })) => {
                collect_contract_expression_referenced_bindings(term, &mut names);
            }
            AnalysisInput::Proposition(proposition @ P::At { .. }) => {
                collect_click_proposition_referenced_bindings(proposition, &mut names);
            }
            _ => return input.any_child(|child| self.reads_unknown(child)),
        }
        // A name that is not known may be bound to a part of such a value.
        !self.unknown.is_empty() && !names.is_subset(&self.known)
    }

    /// `p == C(v)`, for a value `p` of the entry state, says `v` came from it.
    fn state_origins(&mut self, premise: &SyntaxProposition) {
        match premise {
            SyntaxProposition::And(left, right) => {
                self.state_origins(left);
                self.state_origins(right);
            }
            SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } => {
                for (value, parts) in [(left, right), (right, left)] {
                    if is_entry_value(value, self.origins, &self.known) {
                        self.know_parts(parts);
                    }
                }
            }
            _ => {}
        }
    }

    fn know_parts(&mut self, term: &SyntaxTerm) {
        if let SyntaxTerm::AlgebraicConstructor { arguments, .. } = term {
            for argument in arguments {
                self.know_parts(argument);
            }
        } else if let Some(name) = sole_name(term)
            && self.unknown.remove(&name)
        {
            self.known.insert(name);
        }
    }
}
