//! What a generic function's contract may say about a value at two program
//! points.
//!
//! A value of an unbounded `T` can own memory: at `T = Box<u32>`, `v == old(v)`
//! also says the `u32` behind `v` is unchanged. The generic body sees an opaque
//! `v`, which it can keep unchanged only while it holds `T(v)`
//! (`design/abstract-types.md`, "Values that own memory, and `==`"). A
//! quantified `v` is any value, so a clause that reads one at another point,
//! `o == Option<T>::Some(v) implies result == old(v)`, says where `v` came
//! from: a by-value parameter, `old(*p)` for a reference parameter `p`, or a
//! `result` another clause equates to one of these. Another place,
//! `old(p[1])`, is one the call does not hold.
//!
//! Such a clause reads no quantified value at its own point, and none by `at`:
//! the call may have dropped it, and a new box may have its address.
use crate::kernel::{BindingName, ProgramExpression};
use crate::surface::lowering::{
    collect_click_proposition_referenced_bindings, collect_contract_expression_referenced_bindings,
};
use crate::surface::validation::AnalysisInput;
use crate::surface::{
    CUnaryOp, ClickType, ComparisonOperator, Ensure, EnsureClause, FunctionParameter,
    InterfaceType, SyntaxProposition, SyntaxTerm,
};
use std::collections::BTreeSet;

type Names = BTreeSet<BindingName>;

/// The parameters whose values a function takes from its entry state.
struct Origins {
    values: Names,
    /// The reference parameters `p`, whose `old(*p)` is one.
    references: Names,
    /// Whether a clause equates `result` to one of these.
    result: bool,
}

struct Clause<'a> {
    origins: &'a Origins,
    /// The quantified values in scope that can own memory.
    quantified: Names,
    /// The names a term may read at another point.
    known: Names,
    /// A read at another point of a value of unknown origin, or not by `old`.
    unknown: bool,
    /// A read at another point of a quantified value.
    moved: bool,
    /// A read, here, of a quantified value.
    dropped: bool,
}

/// Whether one of `ensures` compares a quantified value across program points
/// without saying where the value comes from, or that the call holds it.
pub(super) fn reads_value_not_held(
    ensures: &[EnsureClause],
    parameters: &[FunctionParameter],
) -> bool {
    let names = |reference: bool| {
        parameters
            .iter()
            .filter(|parameter| parameter.interface_type().pointee().is_some() == reference)
            .map(|parameter| BindingName::from(parameter.name()))
            .collect::<Names>()
    };
    let mut origins = Origins {
        values: names(false),
        references: names(true),
        result: false,
    };
    let mut known = &origins.values | &origins.references;
    known.insert(BindingName::from("result"));
    let propositions = || {
        ensures.iter().filter_map(|clause| match clause.ensure() {
            Ensure::Proposition(proposition) => Some(proposition),
            _ => None,
        })
    };
    origins.result = propositions().any(|proposition| {
        equated(proposition).is_some_and(|sides| {
            sides
                .into_iter()
                .any(|(side, value)| is_result(side) && origins.holds(value, &known))
        })
    });
    propositions().any(|proposition| {
        let mut clause = Clause::new(&origins, known.clone());
        clause.visit(AnalysisInput::Proposition(proposition));
        clause.unknown || clause.moved && clause.dropped
    })
}

/// The first parameter or quantified name of a generic predicate that `body`
/// reads at a program point although its value may be, or hold, a value of a
/// type parameter. A contract calls the predicate without showing that read,
/// so its declaration refuses it. A pointer's cells are read as cells, whose
/// value a proof has to show unchanged.
pub(super) fn owner_read_at_a_point(
    parameters: &[FunctionParameter],
    body: &SyntaxProposition,
) -> Option<BindingName> {
    let body = AnalysisInput::Proposition(body);
    let mut owners = parameters
        .iter()
        .filter(|parameter| holds_type_parameter(parameter.click_type()))
        .map(|parameter| BindingName::from(parameter.name()))
        .collect();
    collect_quantified(body, &holds_type_parameter, &mut owners);
    let mut read = Names::new();
    collect_reads_at_points(body, &mut read);
    owners.intersection(&read).next().cloned()
}

fn collect_reads_at_points(input: AnalysisInput<'_>, names: &mut Names) {
    names_read_at_a_point(input, names);
    input.for_each_child(|child| collect_reads_at_points(child, names));
}

/// The names `input` quantifies over a type that `owns` accepts.
fn collect_quantified(
    input: AnalysisInput<'_>,
    owns: &dyn Fn(&ClickType) -> bool,
    names: &mut Names,
) {
    if let AnalysisInput::Proposition(
        SyntaxProposition::ForAll {
            click_type, name, ..
        }
        | SyntaxProposition::Exists {
            click_type, name, ..
        },
    ) = input
        && owns(click_type)
    {
        names.insert(name.kernel_name());
    }
    input.for_each_child(|child| collect_quantified(child, owns, names));
}

/// The names `input` reads at the point it states, if it states one.
fn names_read_at_a_point(input: AnalysisInput<'_>, names: &mut Names) -> bool {
    match input {
        AnalysisInput::Term(term @ (SyntaxTerm::Old(_) | SyntaxTerm::At { .. })) => {
            collect_contract_expression_referenced_bindings(term, names);
        }
        AnalysisInput::Proposition(proposition @ SyntaxProposition::At { .. }) => {
            collect_click_proposition_referenced_bindings(proposition, names);
        }
        _ => return false,
    }
    true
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
        ClickType::Program(I::Bool | I::Char(_) | I::Int8 | I::Int16 | I::Int32 | I::Int64(_)) => {
            true
        }
        ClickType::Program(ty) => matches!(ty, I::UInt8 | I::UInt16 | I::UInt32 | I::UInt64(_)),
        _ => false,
    }
}

/// The one name `term` is, if it is a name alone.
fn sole_name(term: &SyntaxTerm) -> Option<BindingName> {
    if let SyntaxTerm::ProgramExpression(value) = term {
        return match value {
            ProgramExpression::Variable(name) => Some(name.clone()),
            _ => None,
        };
    }
    let mut names = Names::new();
    if let SyntaxTerm::Binding(_)
    | SyntaxTerm::ProgramBinding(_)
    | SyntaxTerm::AlgebraicVariable { .. } = term
    {
        collect_contract_expression_referenced_bindings(term, &mut names);
    }
    names.pop_first()
}

fn is_result(term: &SyntaxTerm) -> bool {
    sole_name(term) == Some(BindingName::from("result"))
}

/// The two sides of an equality, each with the other.
fn equated(proposition: &SyntaxProposition) -> Option<[(&SyntaxTerm, &SyntaxTerm); 2]> {
    match proposition {
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } => Some([(left, right), (right, left)]),
        _ => None,
    }
}

impl Origins {
    /// Whether `term` is a value the call took from its entry state, read
    /// through names that nothing in the clause hides.
    fn holds(&self, term: &SyntaxTerm, known: &Names) -> bool {
        let (names, name) = match term {
            SyntaxTerm::Old(place) => match place.as_ref() {
                SyntaxTerm::CUnary {
                    op: CUnaryOp::Load,
                    operand,
                } => (&self.references, sole_name(operand)),
                SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer)) => {
                    match pointer.as_ref() {
                        ProgramExpression::Variable(name) => (&self.references, Some(name.clone())),
                        _ => return false,
                    }
                }
                value => (&self.values, sole_name(value)),
            },
            value => (&self.values, sole_name(value)),
        };
        name.is_some_and(|name| names.contains(&name) && known.contains(&name))
    }
}

impl<'a> Clause<'a> {
    fn new(origins: &'a Origins, known: Names) -> Self {
        Self {
            origins,
            quantified: Names::new(),
            known,
            unknown: false,
            moved: false,
            dropped: false,
        }
    }

    fn visit(&mut self, input: AnalysisInput<'_>) {
        use SyntaxProposition as P;
        let scope = (self.quantified.clone(), self.known.clone());
        let mut names = Names::new();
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
                let name = name.kernel_name();
                if is_scalar(click_type) {
                    self.quantified.remove(&name);
                    self.known.insert(name);
                } else {
                    self.known.remove(&name);
                    self.quantified.insert(name);
                }
                self.visit(AnalysisInput::Proposition(body));
            }
            AnalysisInput::Proposition(P::Implies(premise, conclusion)) => {
                let mut premises = vec![premise.as_ref()];
                let mut others = Vec::new();
                while let Some(premise) = premises.pop() {
                    match premise {
                        P::And(left, right) => premises.extend([left.as_ref(), right.as_ref()]),
                        _ if self.states_origin(premise) => {}
                        _ => others.push(premise),
                    }
                }
                for proposition in others.into_iter().chain([conclusion.as_ref()]) {
                    self.visit(AnalysisInput::Proposition(proposition));
                }
            }
            _ if names_read_at_a_point(input, &mut names) => {
                // A name that is not known may be bound to a part of such a value.
                self.unknown |= !self.quantified.is_empty() && !names.is_subset(&self.known);
                self.moved |= !names.is_disjoint(&self.quantified);
                // `at`, alone or inside `old`, may state a point after a drop.
                let mut later = Names::new();
                match input {
                    AnalysisInput::Term(SyntaxTerm::Old(inner)) => {
                        collect_reads_at_points(AnalysisInput::Term(inner), &mut later);
                    }
                    _ => later = names,
                }
                self.unknown |= !later.is_disjoint(&self.quantified);
                // One quantified inside has no premise at the clause's point.
                let mut inside = Names::new();
                collect_quantified(input, &|ty| !is_scalar(ty), &mut inside);
                self.unknown |= !inside.is_empty();
            }
            _ => {
                let mut leaf = true;
                input.for_each_child(|child| {
                    leaf = false;
                    self.visit(child);
                });
                if let (true, AnalysisInput::Term(term)) = (leaf, input) {
                    collect_contract_expression_referenced_bindings(term, &mut names);
                    self.dropped |= !names.is_disjoint(&self.quantified)
                        || !self.quantified.is_empty() && !names.is_subset(&self.known);
                }
            }
        }
        (self.quantified, self.known) = scope;
    }

    /// Whether `premise` is `p == C(v)` for a value `p` of the entry state, so
    /// that `v` came from it.
    fn states_origin(&mut self, premise: &SyntaxProposition) -> bool {
        equated(premise)
            .into_iter()
            .flatten()
            .any(|(value, parts)| {
                let result = self.origins.result
                    && is_result(value)
                    && self.known.contains(&BindingName::from("result"));
                let mut names = Names::new();
                let stated = (result || self.origins.holds(value, &self.known))
                    && self.parts(parts, &mut names);
                if stated {
                    self.known.extend(names);
                }
                stated
            })
    }

    /// The quantified values `term` is built from, if it is built from nothing else.
    fn parts(&self, term: &SyntaxTerm, names: &mut Names) -> bool {
        if let SyntaxTerm::AlgebraicConstructor { arguments, .. } = term {
            return arguments.iter().all(|argument| self.parts(argument, names));
        }
        sole_name(term).is_some_and(|name| self.quantified.contains(&name) && names.insert(name))
    }
}
