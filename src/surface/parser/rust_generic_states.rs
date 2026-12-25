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
//! Such a clause is a list of the places `v` may have: a side of a premise that
//! says where it came from, and `old(v)` in a comparison. Any other is refused:
//! the call may have dropped `v`, and a new box may have its address, so the
//! clause reads no `v` at its own point, and none by `at`.
//!
//! A `match` arm outside such a clause needs no rule while its `==` compares a
//! box by address alone; if it comes to compare contents, it needs this one.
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

/// The names in scope in a clause.
#[derive(Clone)]
struct Scope<'a> {
    origins: &'a Origins,
    /// The quantified values that can own memory.
    quantified: Names,
    /// The names `old` may read.
    known: Names,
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
        let clause = AnalysisInput::Proposition(proposition);
        let (mut owners, mut scalars) = (Names::new(), known.clone());
        collect_quantified(clause, &|ty| !is_scalar(ty), &mut owners);
        collect_quantified(clause, &is_scalar, &mut scalars);
        let mut read = Names::new();
        collect_reads_at_points(clause, &mut read);
        // A name of neither kind may be bound to a part of such a value.
        let reads_owner = !read.is_disjoint(&owners) || !read.is_subset(&scalars);
        let scope = Scope {
            origins: &origins,
            quantified: Names::new(),
            known: known.clone(),
        };
        !owners.is_empty() && reads_owner && !scope.allows(proposition)
    })
}

/// A name that a generic predicate's `body` reads at a program point although
/// its value may be, or hold, a value of a type parameter. A contract calls the
/// predicate without showing that read, so its declaration refuses it. A
/// pointer's cells are read as cells, whose value a proof has to show unchanged.
pub(super) fn owner_read_at_a_point(
    parameters: &[FunctionParameter],
    body: &SyntaxProposition,
) -> Option<BindingName> {
    let body = AnalysisInput::Proposition(body);
    let names = |owns: bool| {
        let mut names = parameters
            .iter()
            .filter(|parameter| holds_type_parameter(parameter.click_type()) == owns)
            .map(|parameter| BindingName::from(parameter.name()))
            .collect();
        collect_quantified(body, &|ty| holds_type_parameter(ty) == owns, &mut names);
        names
    };
    let owners = names(true);
    let others = &names(false) - &owners;
    let mut read = Names::new();
    collect_reads_at_points(body, &mut read);
    // Any other name may be bound to a part of an owner.
    let refused = read.into_iter().find(|name| !others.contains(name));
    refused.filter(|_| !owners.is_empty())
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

impl Scope<'_> {
    /// Whether `clause` has quantified values only where the module allows.
    fn allows(&self, clause: &SyntaxProposition) -> bool {
        use SyntaxProposition as P;
        let mut scope = self.clone();
        match clause {
            P::ForAll {
                click_type,
                name,
                body,
                ..
            } => {
                let name = name.kernel_name();
                if is_scalar(click_type) {
                    scope.quantified.remove(&name);
                    scope.known.insert(name);
                } else {
                    scope.known.remove(&name);
                    scope.quantified.insert(name);
                }
                scope.allows(body)
            }
            P::And(left, right) => self.allows(left) && self.allows(right),
            P::Implies(premise, conclusion) => {
                let (mut premises, mut others) = (vec![premise.as_ref()], Vec::new());
                while let Some(premise) = premises.pop() {
                    match premise {
                        P::And(left, right) => premises.extend([left.as_ref(), right.as_ref()]),
                        _ if scope.states_origin(premise) => {}
                        _ => others.push(premise),
                    }
                }
                others
                    .into_iter()
                    .all(|premise| scope.reads_entry_values(AnalysisInput::Proposition(premise)))
                    && scope.allows(conclusion)
            }
            _ => self.reads_entry_values(AnalysisInput::Proposition(clause)),
        }
    }

    /// Whether `input` reads quantified values by a plain `old` alone.
    fn reads_entry_values(&self, input: AnalysisInput<'_>) -> bool {
        use SyntaxProposition as P;
        let mut names = Names::new();
        match input {
            AnalysisInput::Term(SyntaxTerm::At { .. })
            | AnalysisInput::Proposition(P::At { .. } | P::ForAll { .. } | P::Exists { .. }) => {
                false
            }
            AnalysisInput::Term(SyntaxTerm::Old(value)) => {
                let value = AnalysisInput::Term(value);
                collect_reads_at_points(value, &mut names);
                let plain = names.is_empty();
                names_read_at_a_point(input, &mut names);
                plain && names.is_subset(&self.known)
            }
            _ => {
                let (mut leaf, mut allowed) = (true, true);
                input.for_each_child(|child| {
                    leaf = false;
                    allowed &= self.reads_entry_values(child);
                });
                if let (true, AnalysisInput::Term(term)) = (leaf, input) {
                    collect_contract_expression_referenced_bindings(term, &mut names);
                }
                allowed && names.is_subset(&self.known) && names.is_disjoint(&self.quantified)
            }
        }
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
