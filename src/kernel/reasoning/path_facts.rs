use super::*;
use crate::kernel::CompareRelation;
#[cfg(test)]
use crate::kernel::{constant_i64, constant_u32, constant_u64};

/// Whether a memory fact about `base` established in `range_memory` still
/// describes an available region in `current_memory`: the block must be
/// present in both or absent in both, and no heap allocation that may
/// contain `base` may have been freed in one state but not the other.
/// The second condition is what distinguishes the states for an
/// `ExternalArgument` allocation, whose block survives `free`.
pub(in crate::kernel) fn memory_range_still_available(
    range_memory: &SymbolicMemory,
    current_memory: &SymbolicMemory,
    base: &Address,
    assumptions: &PureFactContext,
) -> bool {
    // A pointer read's synthetic block is not the storage it designates.
    // Use its one defining store, when present, for the lifetime comparison.
    let stored = crate::kernel::eval::pointer_read_over_immediate_store(base);
    let base = stored.as_ref().unwrap_or(base);
    range_memory == current_memory
        || range_memory.has_block(&base.base) == current_memory.has_block(&base.base)
            && range_memory.is_ended_local_address(base)
                == current_memory.is_ended_local_address(base)
            && (range_memory.shares_heap_deallocations_with(current_memory)
                || range_memory.is_deallocated_heap_address(base, assumptions)
                    == current_memory.is_deallocated_heap_address(base, assumptions))
}

#[cfg(test)]
pub(in crate::kernel) fn forall_int32(var: Variable, body: Proposition) -> Proposition {
    crate::kernel::quantifiers::test_forall(Default::default(), var, Sort::INT32, body)
}

pub(in crate::kernel) fn wrap_proof_facts(
    proposition: Proposition,
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    obligations: &[ProofObligation],
) -> Proposition {
    wrap_ambient_proof_facts(
        wrap_local_proof_facts(proposition, facts, obligations),
        &assumptions.prop_facts,
        &assumptions.condition_facts,
    )
}

pub(in crate::kernel) fn wrap_local_proof_facts(
    proposition: Proposition,
    facts: &(impl ExecutionFactSource + ?Sized),
    obligations: &[ProofObligation],
) -> Proposition {
    let proposition = obligations
        .iter()
        .rev()
        .fold(proposition, |body, obligation| {
            Proposition::Implies(Box::new(obligation.proposition().clone()), Box::new(body))
        });

    facts
        .fact_iter()
        .filter(|fact| fact.is_public())
        .filter(|fact| {
            !fact.is_logical_read_equation()
                && !crate::kernel::eval::is_load_variable_defining_fact(fact.proposition())
        })
        .rev()
        .fold(proposition, |body, fact| {
            Proposition::Implies(Box::new(fact.proposition().clone()), Box::new(body))
        })
}

pub(in crate::kernel) fn wrap_ambient_proof_facts(
    proposition: Proposition,
    propositions: &crate::kernel::fact_collections::FactSet<Proposition>,
    conditions: &crate::kernel::ConditionFacts,
) -> Proposition {
    let proposition = propositions
        .scan_for_upkeep()
        .rev()
        .fold(proposition, |body, proposition| {
            Proposition::Implies(Box::new(proposition.clone()), Box::new(body))
        });

    conditions
        .scan_stored_for_upkeep()
        .rev()
        .fold(proposition, |body, (condition, value)| {
            Proposition::Implies(
                Box::new(Proposition::condition_is(condition.clone(), *value)),
                Box::new(body),
            )
        })
}

/// Why one node at the head of a lowered proposition exists.
///
/// Lowering is not an isomorphism from written Surface syntax to kernel
/// propositions: it inserts `Implies` nodes that no Surface connective
/// wrote, guarding a body with a path fact the lowering established or with
/// a load obligation the state did not discharge. A proof step that
/// introduces the head of a lowered goal must know which kind of node it is
/// reaching, because only a written connective consumes a written Surface
/// connective, and a written universal binds a written Surface name to the
/// exact kernel variable the lowering chose.
///
/// One value describes one node. The head chain of a lowered proposition,
/// outermost first, is a [`LoweringIntroductions`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LoweringIntroduction {
    /// An `Implies` inserted by lowering to guard the body with a path fact
    /// the lowering established. No Surface connective corresponds to it.
    PathFactGuard,
    /// An `Implies` inserted by lowering to guard the body with a path
    /// obligation. No Surface connective corresponds to it.
    ObligationGuard,
    /// An `Implies` written as a spec, and therefore Surface, implication.
    WrittenImplication,
    /// A `Not` written as a spec, and therefore Surface, negation.
    WrittenNegation,
    /// A `Not` introduced by a comparison, including an algebraic equality
    /// compared to `false`. There is no written negation to consume.
    ComparisonNegation,
    /// A `ForAll` written as a spec, and therefore Surface, universal.
    /// `name` is the written binder spelling and `variable` is the exact
    /// kernel variable the lowering bound it to. `range` records that the
    /// source wrote it as a range quantifier, `(lo..hi).all(|k| ...)`: the
    /// next head is then the range's membership guard, not a written
    /// implication.
    WrittenUniversal {
        name: BindingName,
        variable: Variable,
        pointer: bool,
        integer: bool,
        range: bool,
    },
}

/// The head chain of a lowered proposition, outermost first: one entry per
/// node reachable through introductions before any other step. A negation
/// marks the end of that chain.
pub type LoweringIntroductions = Vec<LoweringIntroduction>;

pub(in crate::kernel) fn wrap_path_context(
    proposition: Proposition,
    facts: &(impl ExecutionFactSource + ?Sized),
    obligations: &[ProofObligation],
) -> Proposition {
    wrap_path_context_with_introductions(proposition, facts, obligations).0
}

/// [`wrap_path_context`], also reporting the guard nodes it inserted, in the
/// order they appear from the outside in. Both results come from one
/// traversal under one filter, so the record cannot drift from the
/// proposition it describes.
pub(in crate::kernel) fn wrap_path_context_with_introductions(
    proposition: Proposition,
    facts: &(impl ExecutionFactSource + ?Sized),
    obligations: &[ProofObligation],
) -> (Proposition, LoweringIntroductions) {
    let proposition = obligations
        .iter()
        .rev()
        .fold(proposition, |body, obligation| {
            Proposition::Implies(Box::new(obligation.proposition().clone()), Box::new(body))
        });

    // Certified outputs (including read equations and population bounds) are
    // consequences of evaluation, not conditions selecting its path. Keep
    // them in the fact stream, but never turn them into additional hypotheses.
    // Uncertified branch facts and outstanding obligations still guard the goal.
    let retained = || {
        facts.fact_iter().filter(|fact| {
            !fact.is_certified()
                && !fact.is_logical_read_equation()
                && !crate::kernel::eval::is_load_variable_defining_fact(fact.proposition())
        })
    };

    let introductions = retained()
        .map(|_| LoweringIntroduction::PathFactGuard)
        .chain(
            obligations
                .iter()
                .map(|_| LoweringIntroduction::ObligationGuard),
        )
        .collect();

    let proposition = retained().rev().fold(proposition, |body, fact| {
        Proposition::Implies(Box::new(fact.proposition().clone()), Box::new(body))
    });

    (proposition, introductions)
}

pub(in crate::kernel) fn public_execution_pure_facts(
    facts: &(impl ExecutionFactSource + ?Sized),
) -> ExecutionFacts {
    facts.persistent_facts().filtered(|fact| fact.is_public())
}

pub(in crate::kernel) fn memory_effect_execution_facts(
    facts: &(impl ExecutionFactSource + ?Sized),
) -> ExecutionFacts {
    // Internal memory effects and their theorem-backed derivations must
    // survive the public-fact projection. The latter is planning metadata,
    // not an additional path premise, and is consumed when Click constructs
    // the corresponding explicit transport step.
    facts
        .persistent_facts()
        .filtered(ExecutionPureFact::is_memory_effect)
}

fn builtin_condition_value(condition: &crate::kernel::StoredConditionTerm) -> Option<bool> {
    let view = condition.operand_view();
    if view.is_integer_comparison() {
        return crate::kernel::proof::integer_arithmetic::literal_integer_comparison_value(view);
    }
    view.closed_float_predicate_value().or_else(|| {
        crate::kernel::machine_integer::comparison::closed_condition_value(condition.operand_view())
    })
}

pub fn solve_builtin_prop(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) => {
            algebraic_terms_equal(left, right)
        }
        Proposition::Equal(Term::Integer(left), Term::Integer(right)) => left == right,
        Proposition::Equal(Term::Sequence(left), Term::Sequence(right)) => {
            sequence_terms_equal_by_elements(left, right)
        }
        Proposition::SequenceMembership { .. } => {
            crate::kernel::spec::checks_retained_sequence_comparison(
                proposition,
                true,
                |condition, truth| {
                    solve_builtin_prop(&Proposition::condition_is(condition.clone(), truth))
                },
            ) == Some(true)
        }
        Proposition::Equal(left, right) => left == right,
        Proposition::ConditionIs(condition, expected) => {
            builtin_condition_value(condition).is_some_and(|actual| actual == *expected)
        }
        Proposition::And(left, right) => solve_builtin_prop(left) && solve_builtin_prop(right),
        Proposition::Or(left, right) => solve_builtin_prop(left) || solve_builtin_prop(right),
        Proposition::Not(body) => {
            disprove_builtin_prop(body) || conjunction_order_facts_are_inconsistent(body)
        }
        // A guarded proposition is true wherever its guard has no model, and
        // a universal over one is true for the arbitrary binder. Only the
        // unsatisfiable-guard case is decided here; a guard that may hold
        // keeps its consequent as an ordinary obligation.
        Proposition::Implies(antecedent, _) => conjunction_order_facts_are_inconsistent(antecedent),
        Proposition::ForAll { body, .. } => {
            matches!(body.as_ref(), Proposition::Implies(antecedent, _)
                if conjunction_order_facts_are_inconsistent(antecedent))
        }
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide: false,
            ..
        } => bytes.as_const().is_some_and(|bytes| {
            let written = crate::kernel::eval::pointer_read_over_immediate_store(base);
            memory.access_in_bounds(written.as_ref().unwrap_or(base), bytes)
        }),
        Proposition::ResourceSeparate { .. } | Proposition::ResourceContains { .. } => false,
        Proposition::MemoryCanStore {
            memory,
            pointer,
            byte_width,
            ..
        } => memory.access_in_bounds(pointer, *byte_width),
        _ => false,
    }
}

/// A conjunction of signed order facts with no model, such as the guard
/// `t <= k and k < t` of a universal whose range is empty at a loop entry.
/// The check reads only the conjunction's own order facts. A cycle through
/// constants only (`0 <= k and k < 0`) is deliberately not decided here:
/// constant ranges keep their finite-range treatment, whose `enumerate`
/// certificates written proofs rely on.
pub(in crate::kernel) fn conjunction_order_facts_are_inconsistent(
    proposition: &Proposition,
) -> bool {
    let mut facts = Vec::new();
    super::order_reasoning::collect_order_facts_from_assumed_proposition(proposition, &mut facts);
    facts.len() >= 2 && super::order_reasoning::order_facts_form_strict_cycle(&facts)
}

pub(in crate::kernel) fn disprove_builtin_prop(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::ConditionIs(condition, expected) => {
            builtin_condition_value(condition).is_some_and(|actual| actual != *expected)
        }
        Proposition::Equal(Term::Sequence(left), Term::Sequence(right)) => {
            sequence_terms_definitely_distinct(left, right)
        }
        Proposition::SequenceMembership { .. } => {
            crate::kernel::spec::checks_retained_sequence_comparison(
                proposition,
                false,
                |condition, truth| {
                    solve_builtin_prop(&Proposition::condition_is(condition.clone(), truth))
                },
            ) == Some(true)
        }
        Proposition::Equal(Term::ProgramValue(left), Term::ProgramValue(right)) => {
            stored_program_values_definitely_distinct(left, right)
        }
        Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) => {
            if let (Some(a), Some(b)) = (left.quoted_type(), right.quoted_type()) {
                return a.quoted_equality(b) == Some(false);
            }
            if let (Some(a), Some(b)) = (left.packed_type(), right.packed_type()) {
                return a.quoted_equality(b) == Some(false);
            }
            // Different arguments of an opaque call establish no
            // disequality. Only the constructor rule needs its fields.
            if left.algebraic_type() == right.algebraic_type()
                && (left.constructor_variant().is_none() || right.constructor_variant().is_none())
            {
                return false;
            }
            left.native_output()
                .zip(right.native_output())
                .is_some_and(|(a, b)| algebraic_terms_definitely_distinct(a, b))
        }
        // Only two different literals are distinct: unequal Integer terms
        // may still denote one value (`x + y` and `y + x`).
        Proposition::Equal(Term::Integer(left), Term::Integer(right)) => {
            let constant = |term: &crate::kernel::StoredIntegerTerm| {
                term.clone().into_shared().as_constant().cloned()
            };
            matches!((constant(left), constant(right)), (Some(left), Some(right)) if left != right)
        }
        // A null pointer has no provenance, so it shares no allocation.
        Proposition::Predicate { .. }
            if let Some((left, right)) = crate::kernel::assumptions::same_allocation_pointers(
                proposition,
            )
            .or_else(|| crate::kernel::assumptions::pointer_distance_pointers(proposition)) =>
        {
            left.is_null() || right.is_null()
        }
        Proposition::And(left, right) => {
            disprove_builtin_prop(left) || disprove_builtin_prop(right)
        }
        Proposition::Or(left, right) => disprove_builtin_prop(left) && disprove_builtin_prop(right),
        Proposition::Not(body) => solve_builtin_prop(body),
        _ => false,
    }
}

/// The same pure application identity for a typed or a written call.
/// Check the argument grammar first, including deliberately malformed
/// imports. A missing key is never evidence that two inputs coincide.
fn checked_call_identity(
    term: &StoredAlgebraicTerm,
) -> Option<std::sync::Arc<crate::kernel::PureApplicationIdentity>> {
    use crate::kernel::SharedPureApplication;
    if let Some(root) = term.root() {
        let KernelTermNode::AlgebraicCall(call) = root.node() else {
            return None;
        };
        if !root.well_formed_pure_argument() {
            return None;
        }
        return SharedPureApplication::identity_for_argument_roots(
            &call.name,
            call.arguments
                .iter()
                .zip(call.shared_machine_arguments.iter().map(Option::as_ref)),
        );
    }
    let input = term.native_output()?;
    let AlgebraicTermNode::PureFunctionApplication { name, arguments } = &input.node else {
        return None;
    };
    input
        .is_well_formed()
        .then(|| SharedPureApplication::identity_for(name, arguments))
}

fn algebraic_terms_equal(
    left_term: &StoredAlgebraicTerm,
    right_term: &StoredAlgebraicTerm,
) -> bool {
    if left_term.algebraic_type() != right_term.algebraic_type() {
        return false;
    }
    if (left_term.root().is_some() || right_term.root().is_some())
        && left_term.is_function_application()
        && right_term.is_function_application()
        && let (Some(left), Some(right)) = (
            checked_call_identity(left_term),
            checked_call_identity(right_term),
        )
    {
        return left == right;
    }
    let Some((left, right)) = left_term.native_output().zip(right_term.native_output()) else {
        return false;
    };
    if !left.is_well_formed() || !right.is_well_formed() {
        return false;
    }
    // Reflexivity applies to opaque applications and symbolic matches too.
    // This checks exact terms, not injectivity or evaluation of pure calls.
    left.node == right.node
        || {
            let (left, right) = (left_term.kernel_operand(), right_term.kernel_operand());
            algebraic_match_rebuilds_scrutinee(&left, &right)
                || algebraic_match_rebuilds_scrutinee(&right, &left)
        }
        || match (&left.node, &right.node) {
            (
                AlgebraicTermNode::PureFunctionApplication {
                    name: an,
                    arguments: aa,
                },
                AlgebraicTermNode::PureFunctionApplication {
                    name: bn,
                    arguments: ba,
                },
            ) if an == bn => {
                crate::kernel::SharedPureApplication::identity_for(an, aa)
                    == crate::kernel::SharedPureApplication::identity_for(bn, ba)
            }
            _ => false,
        }
}

/// The variable a match arm declares, and whether it binds an algebraic
/// value. A program-carried parameter declares its algebraic variable.
pub(in crate::kernel) fn match_binder(binding: &KernelTerm) -> Option<(bool, Variable)> {
    match binding.node() {
        KernelTermNode::Variable(variable) => Some((
            matches!(binding.ty(), crate::kernel::KernelType::Algebraic(_)),
            *variable,
        )),
        KernelTermNode::ProgramParameter { operand } => match operand.node() {
            KernelTermNode::Variable(variable) => Some((true, *variable)),
            _ => None,
        },
        _ => None,
    }
}

/// Check the arm bodies and binders of a reconstruction: every arm rebuilds
/// its own constructor from distinct binders.
pub(in crate::kernel) fn algebraic_match_rebuilds_scrutinee(
    matched: &KernelTerm,
    other: &KernelTerm,
) -> bool {
    let KernelTermNode::Match(matched) = matched.node() else {
        return false;
    };
    &matched.arguments[0] == other
        && matched
            .arms
            .iter()
            .zip(&matched.arguments[1..])
            .all(|(arm, body)| {
                let KernelTermNode::Constructor(constructor) = body.node() else {
                    return false;
                };
                crate::instrumentation::record_deterministic_work(arm.bindings.len() + 1);
                if constructor.variant != arm.variant || constructor.fields != arm.bindings {
                    return false;
                }
                let mut variables = std::collections::HashSet::with_capacity(arm.bindings.len());
                arm.bindings.iter().all(|binding| {
                    match_binder(binding).is_some_and(|(_, variable)| variables.insert(variable))
                })
            })
}

#[cfg(test)]
#[path = "../../scaling_tests/kernel/reasoning/path_facts/algebraic_reconstruction.rs"]
mod algebraic_reconstruction_scaling_tests;

fn algebraic_terms_definitely_distinct(left: &AlgebraicTerm, right: &AlgebraicTerm) -> bool {
    if !left.is_well_formed() || !right.is_well_formed() {
        return false;
    }
    if left.algebraic_type != right.algebraic_type {
        return true;
    }
    match (&left.node, &right.node) {
        (
            AlgebraicTermNode::Package {
                operation: crate::kernel::PackageOperation::Pack(a),
                ..
            },
            AlgebraicTermNode::Package {
                operation: crate::kernel::PackageOperation::Pack(b),
                ..
            },
        ) => a
            .package_target()
            .zip(b.package_target())
            .is_some_and(|(a, b)| a.quoted_equality(b) == Some(false)),
        (AlgebraicTermNode::TypeValue(a), AlgebraicTermNode::TypeValue(b)) => {
            a.quoted_equality(b) == Some(false)
        }

        (
            AlgebraicTermNode::Constructor {
                variant: left_variant,
                fields: left_fields,
            },
            AlgebraicTermNode::Constructor {
                variant: right_variant,
                fields: right_fields,
            },
        ) => {
            left_variant != right_variant
                || left_fields.len() != right_fields.len()
                || left_fields
                    .iter()
                    .zip(right_fields)
                    .any(|(left, right)| match (left, right) {
                        (AlgebraicValue::Program(left), AlgebraicValue::Program(right)) => {
                            program_values_definitely_distinct(left, right)
                        }
                        (AlgebraicValue::Algebraic(left), AlgebraicValue::Algebraic(right)) => {
                            algebraic_terms_definitely_distinct(left, right)
                        }
                        (AlgebraicValue::Integer(left), AlgebraicValue::Integer(right)) => {
                            matches!(
                                (left.as_const(), right.as_const()),
                                (Some(left), Some(right)) if left != right
                            )
                        }
                        // Fields of one constructor share their sorts; a
                        // mismatched pair is not evidence of distinctness.
                        _ => false,
                    })
        }
        _ => false,
    }
}

fn sequence_terms_equal_by_elements(left: &SequenceTerm, right: &SequenceTerm) -> bool {
    if left.ty().common(right.ty()).is_none() {
        return false;
    }
    let mut left = crate::kernel::spec::sequence_elements(left);
    let mut right = crate::kernel::spec::sequence_elements(right);
    loop {
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if left == right => {}
            (None, None) => return true,
            _ => return false,
        }
    }
}

fn sequence_terms_definitely_distinct(left: &SequenceTerm, right: &SequenceTerm) -> bool {
    if left.ty().common(right.ty()).is_none() {
        return true;
    }
    let mut left = crate::kernel::spec::sequence_elements(left);
    let mut right = crate::kernel::spec::sequence_elements(right);
    loop {
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if program_values_definitely_distinct(left, right) => {
                return true;
            }
            (Some(_), Some(_)) => {}
            (None, None) => return false,
            _ => return true,
        }
    }
}

/// Two stored machine integers of one format up to 64 bits whose literals
/// differ: [`program_values_definitely_distinct`] over stored payloads.
fn stored_program_values_definitely_distinct(
    left: &crate::kernel::StoredProgramValue,
    right: &crate::kernel::StoredProgramValue,
) -> bool {
    left.program_type() == right.program_type()
        && crate::kernel::MachineIntegerType::from_program_type(left.program_type())
            .is_some_and(|format| format.bits() <= 64)
        && matches!(
            (left.machine_literal(), right.machine_literal()),
            (Some(left), Some(right)) if left != right
        )
}

pub(in crate::kernel) fn program_values_definitely_distinct(
    left: &ProgramValue,
    right: &ProgramValue,
) -> bool {
    let (Some((format, left)), Some((other_format, right))) = (
        left.written_integer_operand(),
        right.written_integer_operand(),
    ) else {
        return false;
    };
    if format != other_format || format.bits() > 64 {
        return false;
    }
    let constant = |word: crate::kernel::MachineOperandView<'_>| match word
        .written_literal_bits()?
    {
        (
            crate::kernel::MachineIntegerType::Int32 | crate::kernel::MachineIntegerType::UInt32,
            bits,
        ) => Some(u64::from(constant_u32(bits))),
        (crate::kernel::MachineIntegerType::Int64, bits) => Some(constant_i64(bits) as u64),
        (crate::kernel::MachineIntegerType::UInt64, bits) => Some(constant_u64(bits)),
        _ => None,
    };
    matches!((constant(left), constant(right)), (Some(left), Some(right)) if left != right)
}

/// The element index a byte offset names, *modulo `2^32`*.
///
/// A residue is enough for a disequality and for an exclusion; a caller that
/// reads the answer as a number wants [`exact_element_delta_from_offset`].
/// Either way the answer has to be a residue of the delta, and an
/// `Int64Scaled` one is not: it scales its *64-bit* value, so the 32-bit term
/// holding that value denotes the index only when the value happens to fit
/// `int32`, and `unsigned int k; a[k]` reaches here as
/// `UInt64From32(k)` — a term of a different width from the one every
/// consumer compares it against. This is the arm
/// [`exact_element_delta_from_offset`] already refused, for the same reason,
/// and it is refused here too rather than carried: a width threaded alongside
/// the index would have to be got right independently at each of the dozen
/// consumers and at every certificate that re-checks them, while refusing
/// costs an answer none of them can use.
pub(in crate::kernel) fn shared_element_index_from_offset(
    offset: &AddressOffset,
    element_width: u32,
) -> Option<crate::kernel::SharedMachineIntegerTerm> {
    use crate::kernel::{
        KernelTerm, MachineBinaryOp as B, MachineIntegerType as T, SharedMachineIntegerTerm as S,
    };
    if element_width == 0 {
        return None;
    }
    let constant =
        |n: u32| S::from_shared(T::Int32, KernelTerm::int32_literal(n)).expect("word index");
    let root = |v: &S| KernelTerm::retained_machine_operand(T::Int32, v.operand_view());
    match offset.view() {
        OffsetView::Add(a, b) => {
            if matches!(a.view(), OffsetView::Constant(0)) {
                return shared_element_index_from_offset(b, element_width);
            }
            if matches!(b.view(), OffsetView::Constant(0)) {
                return shared_element_index_from_offset(a, element_width);
            }
            let a = shared_element_index_from_offset(a, element_width)?;
            let b = shared_element_index_from_offset(b, element_width)?;
            S::from_shared(
                T::Int32,
                crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
                    T::Int32,
                    B::Add,
                    root(&a),
                    root(&b),
                ),
            )
        }
        OffsetView::Int32Scaled { index, byte_width } if byte_width == i64::from(element_width) => {
            Some(index)
        }
        OffsetView::Int32Scaled { index, byte_width } if element_width == 1 => {
            let width = u32::try_from(byte_width).ok()?;
            match width {
                0 => Some(constant(0)),
                1 => Some(index),
                _ => S::from_shared(
                    T::Int32,
                    KernelTerm::machine_binary_shared(
                        T::Int32,
                        B::Multiply,
                        [root(&index), root(&constant(width))],
                    ),
                ),
            }
        }
        OffsetView::Constant(bytes) => element_index_literal(bytes, element_width).map(constant),
        _ => None,
    }
}

/// [`element_index_from_offset`] for a caller holding facts, which is the one
/// thing that turns a 64-bit index into a 32-bit one.
///
/// An `Int64Scaled` displacement scales its *64-bit* value, so the term
/// holding that value names an element index only where full-width evidence
/// places it in the signed word range. Exact constants work for either sign;
/// unsigned symbolic values require their native upper bound. Checked scalar
/// aliases preserve that bound, including a constant subtraction whose bound
/// the proof establishes explicitly. No low-word fact establishes high bits.
pub(in crate::kernel) fn shared_element_index_from_offset_with_facts(
    offset: &AddressOffset,
    element_width: u32,
    assumptions: &PureFactContext,
) -> Option<crate::kernel::SharedMachineIntegerTerm> {
    use crate::kernel::{MachineIntegerType as T, MachineOperandView as V};
    let low_word = |v: V<'_>| {
        let root = crate::kernel::KernelTerm::retained_machine_operand(T::UInt64, v)
            .checking_legacy_machine_conversion(T::UInt64, T::UInt32);
        V::Shared(&root).retain(T::Int32)
    };
    if element_width == 0 {
        return None;
    }
    if let Some(index) = shared_element_index_from_offset(offset, element_width) {
        return Some(index);
    }
    match offset.view() {
        OffsetView::Add(left, right) => Some(shared_offset_sum(
            shared_element_index_from_offset_with_facts(left, element_width, assumptions)?,
            shared_element_index_from_offset_with_facts(right, element_width, assumptions)?,
        )),
        OffsetView::Int64Scaled {
            index: value,
            byte_width,
            unsigned,
        } if byte_width == i64::from(element_width) => {
            // The value is sixty-four bits wide, so only a sixty-four-bit
            // fact pins it: a thirty-two-bit one names the low word and
            // leaves the rest, and `exact_signed_constant` accepts those.
            // `unsigned` is part of the question rather than a check after
            // it, because the two readings of one word are different numbers.
            if let Some(index) = crate::kernel::assumptions::exact_sixty_four_bit_constant_view(
                value.operand_view(),
                unsigned,
                assumptions,
            ) {
                return i32::try_from(index)
                    .ok()
                    .map(|index| int32_constant_index(index as u32));
            }
            if !unsigned {
                // A signed index in `0..=INT_MAX` is its own low word.
                return assumptions
                    .int64_index_fits_int32_view(value.operand_view())
                    .then(|| low_word(value.operand_view()));
            }
            let bounded = |candidate: V<'_>| assumptions.uint64_index_fits_int32_view(candidate);
            if bounded(value.operand_view()) {
                return Some(low_word(value.operand_view()));
            }
            // Modular calls can name an unchanged native index through a
            // checked scalar-result equality. Transport the bound through
            // that full-width equality, never through equality of low words.
            for (alias, fact) in assumptions.exact_uint64_equalities(value.operand_view()) {
                crate::instrumentation::record_deterministic_work(1);
                if bounded(alias) {
                    crate::kernel::assumptions::record_implicit_consulted_premises(
                        assumptions,
                        fact,
                    );
                    return Some(low_word(alias));
                }
            }
            // A constant subtraction retains equality of the full-width
            // operands. Its bound must still be proved explicitly; this does
            // not infer nonemptiness or arithmetic ranges from a low word.
            if let Some((T::UInt64, MachineBinaryOp::Subtract, [left, right])) =
                value.operand_view().binary()
                && right.uint64_constant().is_some()
            {
                for (alias, fact) in assumptions.exact_uint64_equalities(left) {
                    crate::instrumentation::record_deterministic_work(1);
                    let candidate =
                        crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
                            T::UInt64,
                            MachineBinaryOp::Subtract,
                            crate::kernel::KernelTerm::retained_machine_operand(T::UInt64, alias),
                            crate::kernel::KernelTerm::retained_machine_operand(T::UInt64, right),
                        );
                    if bounded(V::Shared(&candidate)) {
                        crate::kernel::assumptions::record_implicit_consulted_premises(
                            assumptions,
                            fact,
                        );
                        return Some(low_word(V::Shared(&candidate)));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

/// An element delta split so that it is *exact*: the true delta in `i64` is
/// `sext(index) + constant`.
///
/// [`element_index_from_offset`] answers with one machine word, and that
/// is a lossy answer for anything but an equality. A byte offset is
/// mathematical `i64` — a scaled `int32` offset sign-extends its index
/// before scaling, and `Add` adds exactly — while a machine word is
/// modular, so collapsing a sum of offsets into one machine addition keeps
/// the delta only *modulo* `2^32`. A membership or order conclusion drawn from
/// such a term would be reading a residue as a number.
///
/// Keeping the constant part in `i64` beside the index loses nothing and wraps
/// nothing: every constant byte displacement a struct field or a fixed array
/// subscript contributes lands here, exactly, and only a *second* symbolic
/// index would need an add this cannot do.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct ExactElementDelta {
    /// The one symbolic element index in the delta, or `Constant(0)` when the
    /// delta is wholly constant. Its *signed* value is part of the delta.
    pub(in crate::kernel) index: SharedMachineIntegerTerm,
    /// The exact constant part, in elements. Not reduced to `i32`: a delta far
    /// outside `i32` is still an exact delta, and refusing it here would be a
    /// silent truncation.
    pub(in crate::kernel) constant: i64,
}

impl ExactElementDelta {
    /// The delta of a wholly constant number of elements.
    fn constant(constant: i64) -> Self {
        Self {
            index: int32_constant_index(0),
            constant,
        }
    }

    /// The zero delta: a pointer at its base.
    pub(in crate::kernel) fn zero() -> Self {
        Self::constant(0)
    }

    /// This delta as one retained int32 term whose *signed* value is the delta,
    /// for a caller that states it as an ordinary index bound. `None` when the
    /// two parts cannot be joined without a modular add, which a symbolic index
    /// beside a nonzero constant cannot.
    pub(in crate::kernel) fn as_index_term(&self) -> Option<SharedMachineIntegerTerm> {
        if self.constant == 0 {
            return Some(self.index.clone());
        }
        if !self.is_constant() {
            return None;
        }
        i32::try_from(self.constant)
            .ok()
            .map(|constant| int32_constant_index(constant as u32))
    }

    /// Whether this delta names no symbolic index, so its `i64` value is the
    /// whole of it.
    pub(in crate::kernel) fn is_constant(&self) -> bool {
        self.index.operand_view().word32_constant() == Some(0)
    }

    /// The two deltas added, when at most one of them is symbolic. Two
    /// symbolic indices would need a modular add, which is the loss this type
    /// exists to avoid.
    fn add(self, other: Self) -> Option<Self> {
        let index = match (self.is_constant(), other.is_constant()) {
            (_, true) => self.index,
            (true, false) => other.index,
            (false, false) => return None,
        };
        Some(Self {
            index,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    /// `self - other`, when the subtraction stays exact: either the subtrahend
    /// is constant, or the two symbolic indices cancel.
    ///
    /// Two indices cancel only when their difference is the true one and not a
    /// residue — `4 * i + 3` is three elements above `i + i + i + i` only while
    /// the scaling does not wrap — so the cancellation goes through the same
    /// [`crate::kernel::assumptions::exact_affine_index_difference_views`] every other
    /// membership conclusion uses, and answers `None` without the premise it
    /// needs.
    pub(in crate::kernel) fn subtract(
        self,
        other: Self,
        assumptions: Option<&PureFactContext>,
    ) -> Option<Self> {
        let constant = self.constant.checked_sub(other.constant)?;
        if other.is_constant() {
            return Some(Self {
                index: self.index,
                constant,
            });
        }
        if let Some(difference) = crate::kernel::assumptions::exact_affine_index_difference_views(
            self.index.operand_view(),
            other.index.operand_view(),
            assumptions,
        ) {
            return difference.checked_add(constant).map(Self::constant);
        }
        // Two indices with no constant difference between them. Their modular
        // difference still names the delta while neither is negative, since
        // `sext(a) - sext(b)` then lies in `(-2^31, 2^31)` and the 32-bit
        // subtraction is the subtraction. That is the premise a range restated
        // in another base's coordinates as `b - a` needs, and without it the
        // restated start and the real delta can sit `2^32` elements apart.
        (crate::kernel::assumptions::element_index_is_nonnegative_view(
            self.index.operand_view(),
            assumptions,
        ) && crate::kernel::assumptions::element_index_is_nonnegative_view(
            other.index.operand_view(),
            assumptions,
        ))
        .then(|| Self {
            index: crate::kernel::assumptions::index_binary(
                MachineBinaryOp::Subtract,
                self.index.operand_view(),
                other.index.operand_view(),
            ),
            constant,
        })
    }
}

/// [`element_index_from_offset`] for a caller that needs the delta's value and
/// not merely its residue. See [`ExactElementDelta`].
pub(in crate::kernel) fn exact_element_delta_from_offset(
    offset: &AddressOffset,
    element_width: u32,
) -> Option<ExactElementDelta> {
    if element_width == 0 {
        return None;
    }
    match offset.view() {
        OffsetView::Add(left, right) => exact_element_delta_from_offset(left, element_width)?
            .add(exact_element_delta_from_offset(right, element_width)?),
        OffsetView::Int32Scaled { index, byte_width } if byte_width == i64::from(element_width) => {
            Some(ExactElementDelta { index, constant: 0 })
        }
        OffsetView::Constant(offset) if offset % i64::from(element_width) == 0 => Some(
            ExactElementDelta::constant(offset / i64::from(element_width)),
        ),
        // An `Int64Scaled` index scales its *64-bit* value, which is not the
        // signed value of the 32-bit term holding it, so the term cannot stand
        // for the delta. A constant one has already been folded into
        // `Constant` by `scale_int64`.
        OffsetView::Constant(_)
        | OffsetView::Variable(_)
        | OffsetView::Int32Scaled { .. }
        | OffsetView::Int64Scaled { .. } => None,
    }
}

pub(in crate::kernel) fn common_pointer_offset_element_width(
    left: &AddressOffset,
    right: &AddressOffset,
) -> Option<u32> {
    fn offset_element_width(offset: &AddressOffset) -> Option<u32> {
        match offset.view() {
            OffsetView::Int32Scaled { byte_width, .. }
            | OffsetView::Int64Scaled { byte_width, .. } => {
                u32::try_from(byte_width).ok().filter(|width| *width > 0)
            }
            OffsetView::Add(left, right) => {
                match (offset_element_width(left), offset_element_width(right)) {
                    (Some(left), Some(right)) if left == right => Some(left),
                    (Some(width), None) | (None, Some(width)) => Some(width),
                    (None, None) => None,
                    _ => None,
                }
            }
            OffsetView::Constant(_) | OffsetView::Variable(_) => None,
        }
    }

    match (offset_element_width(left), offset_element_width(right)) {
        (Some(left), Some(right)) if left == right => Some(left),
        (Some(width), None) | (None, Some(width)) => Some(width),
        _ => None,
    }
}

pub(in crate::kernel) fn shared_pointer_byte_offset_from_base(
    pointer: &Address,
    base: &Address,
) -> Option<SharedMachineIntegerTerm> {
    if pointer.base != base.base {
        return None;
    }
    if pointer.offset == base.offset {
        return Some(int32_constant_index(0));
    }
    if matches!(base.offset.view(), OffsetView::Constant(0)) {
        return shared_byte_offset_from_pointer_offset(&pointer.offset);
    }

    // Pointer arithmetic is represented as a binary tree. A field access
    // after an indexed access therefore has the shape
    // `((base + stride) + field)`, rather than a single addition whose left
    // child is exactly `base`. Walk the additive tree so the common base is
    // cancelled before constructing the byte offset; this keeps resource
    // checks independent of harmless grouping differences in pointer
    // arithmetic.
    fn offset_from_nested_base(
        offset: &AddressOffset,
        base: &AddressOffset,
    ) -> Option<SharedMachineIntegerTerm> {
        if offset == base {
            return Some(int32_constant_index(0));
        }
        let OffsetView::Add(left, right) = offset.view() else {
            return None;
        };
        if left == base {
            return shared_byte_offset_from_pointer_offset(right);
        }
        if right == base {
            return shared_byte_offset_from_pointer_offset(left);
        }
        if let Some(left_offset) = offset_from_nested_base(left, base) {
            return Some(shared_offset_sum(
                left_offset,
                shared_byte_offset_from_pointer_offset(right)?,
            ));
        }
        if let Some(right_offset) = offset_from_nested_base(right, base) {
            return Some(shared_offset_sum(
                shared_byte_offset_from_pointer_offset(left)?,
                right_offset,
            ));
        }
        None
    }

    offset_from_nested_base(&pointer.offset, &base.offset).or_else(|| {
        let pointer_offset = shared_byte_offset_from_pointer_offset(&pointer.offset)?;
        let base_offset = shared_byte_offset_from_pointer_offset(&base.offset)?;
        Some(crate::kernel::assumptions::index_binary(
            MachineBinaryOp::Subtract,
            pointer_offset.operand_view(),
            base_offset.operand_view(),
        ))
    })
}

/// The retained `int32` index of the literal `bits`.
fn int32_constant_index(bits: u32) -> SharedMachineIntegerTerm {
    MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(bits))
        .retain(MachineIntegerType::Int32)
}

// Native output boundaries need no arena round trip for a literal. Share its
// width/range rule with the retained builder, while retaining compound indices.
fn element_index_literal(bytes: i64, width: u32) -> Option<u32> {
    if width == 0 || bytes % i64::from(width) != 0 {
        return None;
    }
    i32::try_from(bytes / i64::from(width))
        .ok()
        .map(|index| index as u32)
}

fn shared_offset_sum(
    a: crate::kernel::SharedMachineIntegerTerm,
    b: crate::kernel::SharedMachineIntegerTerm,
) -> crate::kernel::SharedMachineIntegerTerm {
    use crate::kernel::{KernelTerm, MachineIntegerType as T, MachineOperandView as V};
    let root = crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
        T::Int32,
        MachineBinaryOp::Add,
        KernelTerm::retained_machine_operand(T::Int32, a.operand_view()),
        KernelTerm::retained_machine_operand(T::Int32, b.operand_view()),
    );
    V::Shared(&root).retain(T::Int32)
}

pub(in crate::kernel) fn shared_byte_offset_from_pointer_offset(
    offset: &AddressOffset,
) -> Option<crate::kernel::SharedMachineIntegerTerm> {
    use crate::kernel::{KernelTerm, MachineIntegerType as T, MachineOperandView as V};
    let constant = int32_constant_index;
    match offset.view() {
        OffsetView::Constant(offset) => (i32::MIN as i64..=i32::MAX as i64)
            .contains(&offset)
            .then_some(constant((offset as i32) as u32)),
        OffsetView::Add(left, right) => Some(shared_offset_sum(
            shared_byte_offset_from_pointer_offset(left)?,
            shared_byte_offset_from_pointer_offset(right)?,
        )),
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => {
            let width = u32::try_from(byte_width).ok()?;
            match width {
                0 => Some(constant(0)),
                1 => Some(value),
                _ => Some(
                    V::Shared(&KernelTerm::machine_binary_shared(
                        T::Int32,
                        MachineBinaryOp::Multiply,
                        [
                            KernelTerm::retained_machine_operand(T::Int32, value.operand_view()),
                            KernelTerm::retained_machine_operand(
                                T::Int32,
                                constant(width).operand_view(),
                            ),
                        ],
                    ))
                    .retain(T::Int32),
                ),
            }
        }
        OffsetView::Int64Scaled { byte_width: 0, .. } => Some(constant(0)),
        // A 64-bit index is not a 32-bit byte residue, even when its stride
        // is one. Callers that need its numeric value must use a 64-bit bound.
        OffsetView::Int64Scaled { .. } | OffsetView::Variable(_) => None,
    }
}

/// Read the written 32-bit byte span as elements without rebuilding its word.
pub(in crate::kernel) fn element_count_from_byte_operand(
    bytes: crate::kernel::MachineOperandView<'_>,
    element_width: u32,
) -> Option<crate::kernel::KernelTerm> {
    use crate::kernel::{KernelTerm, MachineBinaryOp, MachineIntegerType as T, WrittenMachineLeaf};
    if element_width == 0 {
        return None;
    }
    if element_width == 1 {
        return Some(KernelTerm::written_machine_operand_view(T::Int32, bytes));
    }
    if let Some((T::Int32, MachineBinaryOp::Multiply, [left, right])) = bytes.binary() {
        let width = Some(WrittenMachineLeaf::Literal(
            T::Int32,
            u128::from(element_width),
        ));
        if right.written_leaf() == width {
            return Some(KernelTerm::written_machine_operand_view(T::Int32, left));
        }
        if left.written_leaf() == width {
            return Some(KernelTerm::written_machine_operand_view(T::Int32, right));
        }
    }
    let bits = bytes.written_word32()?;
    bits.is_multiple_of(element_width)
        .then(|| KernelTerm::int32_literal(bits / element_width))
}

/// The element count of a 64-bit (`uint64`) byte count: `n` of `n * w` at
/// `uint64`, or a `uint64` constant divisible by `w`.
///
/// Reading `n * w` as `n` elements needs the product not to have wrapped. A
/// heap block's `uint64` size is admitted only once `n <= PTRDIFF_MAX / w`
/// is decided for each constant factor `w` of a top-level product
/// (`allocation_size_validity_refusal` in `eval/statements.rs`), so this is
/// for such sizes only, never for an arbitrary `uint64` term.
pub(in crate::kernel) fn uint64_element_count_from_byte_operand(
    bytes: crate::kernel::MachineOperandView<'_>,
    element_width: u32,
) -> Option<crate::kernel::KernelTerm> {
    use crate::kernel::{KernelTerm, MachineBinaryOp, MachineIntegerType as T, WrittenMachineLeaf};
    if element_width == 0 {
        return None;
    }
    if element_width == 1 {
        return Some(KernelTerm::written_machine_operand_view(T::UInt64, bytes));
    }
    if let Some((T::UInt64, MachineBinaryOp::Multiply, [left, right])) = bytes.binary() {
        let width = Some(WrittenMachineLeaf::Literal(
            T::UInt64,
            u128::from(element_width),
        ));
        if right.written_leaf() == width {
            return Some(KernelTerm::written_machine_operand_view(T::UInt64, left));
        }
        if left.written_leaf() == width {
            return Some(KernelTerm::written_machine_operand_view(T::UInt64, right));
        }
    }
    let width = u64::from(element_width);
    let bits = bytes.written_unsigned64_constant()?;
    bits.is_multiple_of(width)
        .then(|| KernelTerm::machine_word(T::UInt64, u128::from(bits / width)))
}

/// An admitted 64-bit allocation size and a byte count `bytes` in the size's
/// elements: `(n, ceil(bytes / k))` for `n * k` with a constant `k`, else
/// `(size, bytes)`. Then `bytes <= size` iff `ceil(bytes / k) <= n`, and
/// `size < bytes` iff `n < ceil(bytes / k)`.
///
/// Like [`uint64_element_count_from_byte_operand`], this is exact only for a heap
/// size admitted with `n <= PTRDIFF_MAX / k` decided
/// (`uint64_allocation_size_bytes_are_exact` in `eval/statements.rs`), so that
/// `n * k` did not wrap; never for an arbitrary `uint64` term.
pub(in crate::kernel) fn uint64_size_in_elements(
    size: crate::kernel::MachineOperandView<'_>,
    bytes: u64,
) -> (crate::kernel::MachineOperandView<'_>, u64) {
    if let Some((
        crate::kernel::MachineIntegerType::UInt64,
        crate::kernel::MachineBinaryOp::Multiply,
        [left, right],
    )) = size.binary()
    {
        match (
            left.written_unsigned64_constant(),
            right.written_unsigned64_constant(),
        ) {
            (_, Some(width)) if width > 0 => return (left, bytes.div_ceil(width)),
            (Some(width), _) if width > 0 => return (right, bytes.div_ceil(width)),
            _ => {}
        }
    }
    (size, bytes)
}

/// A byte offset `index * stride + field` into an array of `stride`-byte
/// elements, as a struct array element's field address is formed: a scaled
/// index, plus a constant. A signed 64-bit `index` (`signed`) is C's
/// `ptrdiff_t` reading of the index, an unsigned one its `size_t` value.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct ScaledElementOffset {
    pub(in crate::kernel) index: crate::kernel::SharedMachineIntegerTerm,
    pub(in crate::kernel) signed: bool,
    pub(in crate::kernel) stride: i64,
    pub(in crate::kernel) field: i64,
}

/// The [`ScaledElementOffset`] an offset spells: `i` scaled by `w`
/// (`Int32Scaled`, sign extended, or `Int64Scaled`), or a byte displacement
/// `(int64)i * w` (an `Int64Scaled` of width one whose value is the `int64`
/// product with a positive constant, the front end's spelling of `&p[i]` for
/// a struct `p`), plus at most one constant. The product is read as `i`
/// elements: a caller's bound `0 <= i <= n` with `n <= PTRDIFF_MAX / w`
/// rules out its overflow.
pub(in crate::kernel) fn scaled_element_offset(
    offset: &AddressOffset,
) -> Option<ScaledElementOffset> {
    let (scaled, field) = match offset.view() {
        OffsetView::Add(left, right) => match (left.view(), right.view()) {
            (_, OffsetView::Constant(field)) => (left, field),
            (OffsetView::Constant(field), _) => (right, field),
            _ => return None,
        },
        _ => (offset, 0),
    };
    use crate::kernel::{
        KernelTerm, MachineBinaryOp, MachineIntegerType as Ty, SharedMachineIntegerTerm,
    };
    let (index, signed, stride) = match scaled.view() {
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => {
            let root = KernelTerm::retained_machine_operand(Ty::Int32, value.operand_view());
            let wide = root.checking_legacy_machine_conversion(Ty::Int32, Ty::Int64);
            (
                SharedMachineIntegerTerm::from_shared(Ty::Int64, wide)?,
                true,
                byte_width,
            )
        }
        OffsetView::Int64Scaled {
            index: value,
            byte_width: 1,
            unsigned: false,
        } => match value.operand_view().binary() {
            Some((Ty::Int64, MachineBinaryOp::Multiply, [left, right])) => {
                match (left.int64_constant(), right.int64_constant()) {
                    (None, Some(stride)) => (left.retain(Ty::Int64), true, stride),
                    (Some(stride), None) => (right.retain(Ty::Int64), true, stride),
                    _ => (value.clone(), true, 1),
                }
            }
            _ => (value.clone(), true, 1),
        },
        OffsetView::Int64Scaled {
            index: value,
            byte_width,
            unsigned,
        } => (value, !unsigned, byte_width),
        _ => return None,
    };
    (stride > 0).then_some(ScaledElementOffset {
        index,
        signed,
        stride,
        field,
    })
}

/// The conditions that place an element index at most `count`, or below it
/// when `strict`, for a `count` at most `PTRDIFF_MAX`: `index <= count` at
/// `uint64` for an unsigned index; for a signed one, the same unsigned
/// comparison of its bits when the facts decide it, since for such a
/// `count`, `0 <= index <= count` signed iff `index <= count` unsigned, and
/// otherwise `0 <= index` and `index <= count` at `int64`. A `size_t` index
/// converted to `ptrdiff_t` keeps its `uint64` facts; a `long` one has
/// signed facts.
pub(in crate::kernel) fn wide_index_bound_conditions(
    index: &crate::kernel::SharedMachineIntegerTerm,
    signed: bool,
    count: crate::kernel::MachineOperandView<'_>,
    strict: bool,
    assumptions: &PureFactContext,
) -> Vec<StoredConditionTerm> {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views as compare;
    use crate::kernel::{MachineIntegerType as Ty, MachineOperandView as View};
    let relation = if strict {
        CompareRelation::LessThan
    } else {
        CompareRelation::LessEqual
    };
    let unsigned = compare(Ty::UInt64, relation, [index.operand_view(), count]);
    if !signed || assumptions.decide_boolean_operand(unsigned.producer_view()) == Some(true) {
        return vec![unsigned];
    }
    let signed_literal;
    let signed_extension;
    let count = if let Some((Ty::UInt64, bits)) = count.written_literal_bits() {
        signed_literal = KernelTerm::machine_word(Ty::Int64, u128::from(bits as u64));
        View::Shared(&signed_literal)
    } else {
        use crate::kernel::MachineCastSpelling as Cast;
        match count.cast() {
            Some((Cast::UInt64FromInt64, _, _, input)) => input,
            // The signed reading of a widened word widens it to `int64`.
            Some((spelling @ (Cast::UInt64From32 | Cast::UInt64FromInt32), from, _, input)) => {
                let spelling = if spelling == Cast::UInt64From32 {
                    Cast::Int64FromUInt32
                } else {
                    Cast::Int64From32
                };
                signed_extension =
                    KernelTerm::machine_cast_folded(spelling, from, Ty::Int64, input);
                View::Shared(&signed_extension)
            }
            _ => count,
        }
    };
    let zero = KernelTerm::machine_word(Ty::Int64, 0);
    vec![
        compare(
            Ty::Int64,
            CompareRelation::GreaterEqual,
            [index.operand_view(), View::Shared(&zero)],
        ),
        compare(Ty::Int64, relation, [index.operand_view(), count]),
    ]
}

pub(in crate::kernel) fn add_path_fact(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    proposition: Proposition,
) -> Option<()> {
    add_path_fact_with_visibility(facts, assumptions, proposition, true)
}

pub(in crate::kernel) fn add_path_fact_with_visibility(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    proposition: Proposition,
    public: bool,
) -> Option<()> {
    add_path_fact_with_visibility_after_effect(facts, assumptions, proposition, public, false)
}

fn add_path_fact_with_visibility_after_effect(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    proposition: Proposition,
    public: bool,
    certified_after_effect: bool,
) -> Option<()> {
    if let Proposition::ConditionIs(condition, value) = proposition {
        if condition.producer_view().overflow().is_some() {
            return add_condition_path_fact_with_visibility(
                facts,
                assumptions,
                condition,
                value,
                public,
                certified_after_effect,
            );
        }
        if condition.is_pointer_equality() {
            return add_condition_path_fact_with_visibility(
                facts,
                assumptions,
                condition,
                value,
                public,
                certified_after_effect,
            );
        }
        if let Some(known) = PureFactContext::decide_intrinsic_operand(condition.operand_view()) {
            return (known == value).then_some(());
        }
        let opposite = Proposition::condition_is(condition.clone(), !value);
        if !certified_after_effect && assumptions.proves_exact(&opposite) {
            return None;
        }
        let proposition = Proposition::condition_is(condition, value);
        if !certified_after_effect && assumptions.proves_exact(&proposition) {
            return Some(());
        }
        return insert_condition_path_fact(facts, proposition, opposite, public);
    }

    // Redundant-fact suppression is an exact test only. A general proof that
    // the path fact already follows is proof search inside lowering; keeping
    // the fact instead costs one fact-store entry and keeps the path's public
    // post-state exact.
    if assumptions.proves_exact(&proposition) || facts.contains_proposition(&proposition) {
        return Some(());
    }

    facts.push(if public {
        ExecutionPureFact::new(proposition)
    } else {
        ExecutionPureFact::internal(proposition)
    });
    Some(())
}

pub(in crate::kernel) fn add_condition_path_fact(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    condition: impl Into<StoredConditionTerm>,
    value: bool,
) -> Option<()> {
    add_condition_path_fact_with_visibility(facts, assumptions, condition, value, true, false)
}

pub(in crate::kernel) fn add_internal_condition_path_fact(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    condition: impl Into<StoredConditionTerm>,
    value: bool,
) -> Option<()> {
    add_condition_path_fact_with_visibility(facts, assumptions, condition, value, false, false)
}

fn add_condition_path_fact_with_visibility(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    condition: impl Into<StoredConditionTerm>,
    value: bool,
    public: bool,
    certified_after_effect: bool,
) -> Option<()> {
    // A fact certified after a memory effect is part of that transition's
    // public post-state, even when the pre-effect assumptions can derive the
    // same truth value. Dropping it here loses the exact state fact that a
    // later statement (and its surface certificate) may require.
    let condition = condition.into();
    if let Some(known) = assumptions.exact_written_condition_value(&condition) {
        if known == value && !certified_after_effect {
            return Some(());
        }
        if known != value && !certified_after_effect {
            return None;
        }
    }
    if let Some(known) = PureFactContext::decide_intrinsic_operand(condition.producer_view()) {
        return (known == value).then_some(());
    }
    // Only the fast decisions settle a path fact; one they leave open is
    // added (`docs/internals/verification-efficiency.md`).
    let known = assumptions.stored_difference_decision(&condition);
    if let Some(known) = known {
        if known == value && !certified_after_effect {
            return Some(());
        }
        if known != value && !certified_after_effect {
            return None;
        }
    }

    let opposite = Proposition::condition_is(condition.clone(), !value);
    let proposition = Proposition::condition_is(condition, value);
    insert_condition_path_fact(facts, proposition, opposite, public)
}

fn insert_condition_path_fact(
    facts: &mut ExecutionFacts,
    proposition: Proposition,
    opposite: Proposition,
    public: bool,
) -> Option<()> {
    if facts.contains_proposition(&proposition) {
        return Some(());
    }
    if facts.contains_proposition(&opposite) {
        return None;
    }
    facts.push(if public {
        ExecutionPureFact::new(proposition)
    } else {
        ExecutionPureFact::internal(proposition)
    });
    Some(())
}

/// [`add_address_offset_equality_execution_pure_facts`] for two addresses of
/// one block, keeping both addresses beside the case condition it adds: the
/// condition keeps only their offsets, and a raiser spells the case as the
/// written address comparison.
pub(in crate::kernel) fn add_address_equality_case_execution_pure_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    left: &Address,
    right: &Address,
    value: bool,
) -> Option<()> {
    let before = facts.len();
    add_address_offset_equality_execution_pure_facts(
        facts,
        assumptions,
        left.offset.clone(),
        right.offset.clone(),
        value,
    )?;
    let case = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(&left.offset, &right.offset),
        value,
    );
    for index in before..facts.len() {
        if facts.get_mut(index).proposition() == &case {
            let fact = facts.get_mut(index);
            *fact = fact
                .clone()
                .with_compared_addresses([left.clone(), right.clone()]);
            break;
        }
    }
    Some(())
}

pub(in crate::kernel) fn add_address_offset_equality_execution_pure_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    left: AddressOffset,
    right: AddressOffset,
    value: bool,
) -> Option<()> {
    add_condition_path_fact(
        facts,
        assumptions,
        StoredConditionTerm::address_offset_equal(&left, &right),
        value,
    )?;

    // A single wide stride is exact, not modular multiplication. Dividing
    // a constant multiple by its nonzero stride gives an equivalent native
    // index comparison in both polarities, without truncating to 32 bits.
    let wide_index_condition = |scaled: &AddressOffset, constant: &AddressOffset| {
        let OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } = scaled.view()
        else {
            return None;
        };
        let OffsetView::Constant(target) = constant.view() else {
            return None;
        };
        if target.checked_rem(byte_width)? != 0 {
            return None;
        }
        let element = target.checked_div(byte_width)?;
        let (format, constant) = if unsigned {
            (
                MachineIntegerType::UInt64,
                KernelTerm::machine_word(
                    MachineIntegerType::UInt64,
                    u128::from(u64::try_from(element).ok()?),
                ),
            )
        } else {
            (
                MachineIntegerType::Int64,
                KernelTerm::machine_word(MachineIntegerType::Int64, u128::from(element as u64)),
            )
        };
        Some(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format,
                crate::kernel::CompareRelation::Equal,
                [
                    index.operand_view(),
                    crate::kernel::MachineOperandView::Shared(&constant),
                ],
            ),
        )
    };
    if let Some(condition) =
        wide_index_condition(&left, &right).or_else(|| wide_index_condition(&right, &left))
    {
        add_condition_path_fact(facts, assumptions, condition, value)?;
    }

    // The element index a byte offset folds to is that offset divided by the
    // element width, *modulo* `2^32`: every leaf contributes a whole multiple
    // of the width, but the machine addition folds the pieces modularly.
    //
    // That makes the two directions different statements. Equal offsets have
    // equal residues, so the affirmative half is arithmetic and needs no
    // premise. Different offsets need not have different residues: `p + i + j`
    // and `p + k` are `2^34` bytes apart at `i == j == i32::MAX`, `k == -2`,
    // and their indices are the same `-2`. Recording `i + j != k` there is
    // recording a false fact, which proves anything.
    //
    // So the disequality is recorded only where each fold is the sum —
    // `rebuilt_offset_is_exact` on the element path, the same premise the
    // opposite polarity of the same question already asks for in
    // `exact_or_unequal`, and exact for the opposite reason: there a residue
    // may refute an offset equality and may not affirm one, while here an
    // offset disequality may not be read off a residue that could have
    // wrapped onto it.
    if let (Some(left_index), Some(right_index)) = (
        shared_element_index_from_offset(&left, 4),
        shared_element_index_from_offset(&right, 4),
    ) && (value
        || assumptions.element_index_rebuild_is_exact(&left)
            && assumptions.element_index_rebuild_is_exact(&right))
    {
        add_condition_path_fact(
            facts,
            assumptions,
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [left_index.operand_view(), right_index.operand_view()],
            ),
            value,
        )?;
    } else if let Some((index, element)) = single_scaled_index_equal_to_constant(&left, &right)
        .or_else(|| single_scaled_index_equal_to_constant(&right, &left))
    {
        add_condition_path_fact(
            facts,
            assumptions,
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    index.operand_view(),
                    MachineOperandView::Shared(&KernelTerm::int32_literal(element as u32)),
                ],
            ),
            value,
        )?;
    }

    Some(())
}

/// `scaled == constant` as the index it selects, when `scaled` is one scaled
/// `int32` index plus constants, `sext(x) * stride + c`: `x * 8 + 4 == 12`
/// holds exactly when `x == 1`. The offset sum is exact, so the equivalence
/// holds in both polarities, at any stride. `None` when the constant is not
/// one of the offsets the index reaches; the offset equality then folds to
/// false (see `pointer_offsets_differ_by_residue`).
pub(in crate::kernel) fn single_scaled_index_equal_to_constant<'term>(
    scaled: &'term AddressOffset,
    constant: &AddressOffset,
) -> Option<(&'term SharedMachineIntegerTerm, i32)> {
    let target = constant.as_const()?;
    let (leaves, offset) = scaled.int32_scaled_linear_form()?;
    let [(index, stride)] = leaves.as_slice() else {
        return None;
    };
    let delta = target.checked_sub(offset)?;
    if *stride == 0 || delta % stride != 0 {
        return None;
    }
    i32::try_from(delta / stride)
        .ok()
        .map(|element| (*index, element))
}

pub(in crate::kernel) fn add_proof_obligation(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    proposition: Proposition,
) -> Option<()> {
    add_proof_obligation_with_context(obligations, assumptions, proposition, None)
}

pub(in crate::kernel) fn add_proof_obligation_with_context(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    proposition: Proposition,
    context: Option<&str>,
) -> Option<()> {
    if let Proposition::ConditionIs(condition, value) = proposition {
        return add_condition_obligation(obligations, assumptions, condition, value, context);
    }

    // Obligation suppression keeps two routes: the exact fact index, and the
    // retained atomic memory/resource checkers for a proposition that is
    // already one of those atomic shapes. A proposition with logical
    // structure is emitted as an obligation instead of being discharged by a
    // proof search inside lowering.
    let defer_contextual_proof = assumptions.should_defer_non_exact_loadability_obligations()
        && matches!(proposition, Proposition::MemoryLoadable { .. });
    if assumptions.proves_exact(&proposition)
        || !defer_contextual_proof && assumptions.proves_atomic_memory_or_resource(&proposition)
        || obligations
            .iter()
            .any(|obligation| obligation.proposition == proposition)
    {
        return Some(());
    }

    let obligation = ProofObligation::new(proposition);
    obligations.push(match context {
        Some(context) => obligation.with_context(context),
        None => obligation,
    });
    Some(())
}

/// Whether `proposition` is one bare condition that the frozen condition
/// checker already decides with the value it asserts.
///
/// This is the migration's sanctioned replacement for a general prover call
/// on a bare `ConditionIs`: it adds no theory, traverses no logical
/// structure, and answers nothing about a proposition of any other shape.
fn bare_condition_is_decided(assumptions: &PureFactContext, proposition: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, value) = proposition else {
        return false;
    };
    if *value
        && let Some((MachineIntegerType::Int64, CompareRelation::Equal, [left, right])) =
            condition.producer_view().comparison()
        && assumptions.equality_graph.are_uint64_equal(left, right)
    {
        crate::kernel::assumptions::record_implicit_consulted_premises(assumptions, proposition);
        return true;
    }
    if PureFactContext::decide_intrinsic_operand(condition.producer_view()) == Some(*value) {
        return true;
    }
    !assumptions.should_defer_non_exact_condition_reasoning()
        && assumptions.decide_boolean_operand(condition.producer_view()) == Some(*value)
}

fn call_input_equality_needs_indexed_evidence(condition: &StoredConditionTerm) -> bool {
    let view = condition.producer_view();
    matches!(
        view.comparison(),
        Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64,
            CompareRelation::Equal,
            _,
        ))
    ) || condition.pointer_equality().is_some()
}

/// Retain logical input evidence from the incoming checked context only.
/// Unlike call checking, retention must not redo memory/ownership derivation.
/// Machine and pointer equality use indexed evidence or intrinsic decisions;
/// the broader checker can enter memory resolution even for scalar terms.
pub(in crate::kernel) fn call_input_fact_is_already_known(
    assumptions: &PureFactContext,
    proposition: &Proposition,
) -> bool {
    let available = |side: &Proposition| {
        assumptions.states_required_goal(side)
            || assumptions.proves_exact(side)
            || assumptions.contains_known(side)
            || matches!(side, Proposition::ConditionIs(condition, value)
                if PureFactContext::decide_intrinsic_operand(condition.producer_view()) == Some(*value)
                    || !call_input_equality_needs_indexed_evidence(condition)
                        && bare_condition_is_decided(assumptions, side))
    };
    crate::kernel::primitives::first_unavailable_connective_side(proposition, &available).is_none()
}

/// Discharge a required obligation using indexed facts, frozen atomic
/// checkers, and the same goal-local AND/OR rule as `close()`. This does
/// not unfold definitions, eliminate implications, or instantiate binders.
pub(in crate::kernel) fn required_obligation_is_exactly_discharged(
    assumptions: &PureFactContext,
    proposition: &Proposition,
) -> bool {
    required_obligation_is_exactly_discharged_or(assumptions, proposition, &|_| None)
}

/// The same check, where `decided` answers some sides itself, such as whether a
/// byte can be read. The facts are asked about a side only where it does not.
pub(in crate::kernel) fn required_obligation_is_exactly_discharged_or(
    assumptions: &PureFactContext,
    proposition: &Proposition,
    decided: &impl Fn(&Proposition) -> Option<bool>,
) -> bool {
    let directly_available = |side: &Proposition| {
        decided(side).unwrap_or_else(|| {
            assumptions.states_required_goal(side)
                || assumptions.proves_exact(side)
                || bare_condition_is_decided(assumptions, side)
                || assumptions.proves_atomic_memory_or_resource(side)
                || assumptions.contains_known(side)
        })
    };
    // Preserve the existing direct route, including alpha-equivalent held
    // propositions and its shared lazy index. Walk connective structure only
    // when that route leaves the whole goal unresolved.
    if directly_available(proposition) {
        return true;
    }
    if !matches!(proposition, Proposition::And(..) | Proposition::Or(..)) {
        return false;
    }
    crate::kernel::primitives::first_unavailable_connective_side(proposition, &|side| {
        if matches!(side, Proposition::Or(..)) {
            // A held disjunction can shortcut the walk. Otherwise check its
            // leaves, without running builtin solving or alpha key creation
            // over every subtree of a long goal.
            return decided(side) == Some(true)
                || assumptions.is_one_pointer_or_apart(side)
                || assumptions.has_disjunction_facts()
                    && assumptions.contains_proposition_fact(side);
        }
        directly_available(side)
    })
    .is_none()
}

/// Emits one required verification condition, carrying the head chain the
/// lowering that built `proposition` recorded for it when there is one.
pub(in crate::kernel) fn add_required_proof_obligation_with_context(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    proposition: Proposition,
    context: Option<&str>,
    introductions: Option<&std::sync::Arc<LoweringIntroductions>>,
) {
    insert_required_obligation(
        ObligationPolicy::VerificationCondition,
        obligations,
        assumptions,
        proposition,
        context,
        introductions,
        None,
        false,
        false,
    );
}

enum ObligationPolicy {
    VerificationCondition,
    WithoutSearch,
}

#[allow(clippy::too_many_arguments)]
fn insert_required_obligation(
    policy: ObligationPolicy,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    proposition: Proposition,
    context: Option<&str>,
    introductions: Option<&std::sync::Arc<LoweringIntroductions>>,
    call_site: Option<&std::sync::Arc<CallRequirementSource>>,
    statement_entry_required: bool,
    live_view_write: bool,
) {
    if !statement_entry_required && !assumptions.retains_required_obligations() {
        let discharged = match policy {
            ObligationPolicy::VerificationCondition => {
                required_obligation_is_exactly_discharged(assumptions, &proposition)
            }
            ObligationPolicy::WithoutSearch => {
                selected_obligation_is_stated(assumptions, &proposition)
            }
        };
        if discharged {
            return;
        }
    }
    let mut obligation = match policy {
        ObligationPolicy::WithoutSearch if !statement_entry_required => {
            ProofObligation::new(proposition)
        }
        _ => ProofObligation::verification_condition(proposition),
    }
    .with_shared_introductions(introductions)
    .with_statement_entry_required(statement_entry_required);
    obligation.live_view_write = live_view_write;
    if let Some(call_site) = call_site {
        obligation = obligation.with_call_requirement_site(call_site.clone());
    }
    let obligation = match context {
        Some(context) => obligation.with_context(context),
        None => obligation,
    };
    if let Some(existing) = obligations.iter_mut().find(|existing| {
        existing.proposition == obligation.proposition
            && existing.statement_entry_required == statement_entry_required
    }) {
        match (
            existing.call_requirement_site(),
            obligation.call_requirement_site(),
        ) {
            (None, Some(_)) => {
                // Replace the complete tuple, not only source metadata.
                *existing = obligation;
                return;
            }
            (Some(_), None) | (None, None) => return,
            (Some(existing), Some(incoming)) if existing.as_ref() == incoming.as_ref() => return,
            (Some(_), Some(_)) => {
                // Distinct source carriers remain finite alternatives. One
                // checked Have can discharge equal propositions from both.
                obligations.push(obligation);
                return;
            }
        }
    }
    obligations.push(obligation);
}

/// The same, suppressing only by the exact fact index, and carrying the same
/// recorded head chain.
pub(in crate::kernel) fn add_required_proof_obligation_without_search(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    proposition: Proposition,
    context: Option<&str>,
    introductions: Option<&std::sync::Arc<LoweringIntroductions>>,
) {
    insert_required_obligation(
        ObligationPolicy::WithoutSearch,
        obligations,
        assumptions,
        proposition,
        context,
        introductions,
        None,
        false,
        false,
    );
}

// An explicit obligation can name an already held machine comparison using
// shared observations. Select its original premise from the existing endpoint
// indexes; do not expose new aliases to general automatic condition search.
fn selected_obligation_is_stated(assumptions: &PureFactContext, proposition: &Proposition) -> bool {
    if assumptions.proves_exact(proposition) {
        return true;
    }
    match proposition {
        Proposition::ConditionIs(condition, truth) => {
            let Some(source) =
                assumptions.selected_comparison_source(condition.producer_view(), *truth)
            else {
                return false;
            };
            crate::kernel::assumptions::record_implicit_consulted_premises(assumptions, source);
            true
        }
        // A resource folded again is separate from what it was separate from
        // while it covers the same memory. The fold stated what it covers, so
        // each container costs one lookup of the exact fact.
        Proposition::ResourceSeparate { left, right } => {
            let Some(premises) = assumptions.stated_separation_premises(left, right) else {
                return false;
            };
            for premise in &premises {
                crate::kernel::assumptions::record_implicit_consulted_premises(
                    assumptions,
                    premise,
                );
            }
            true
        }
        Proposition::And(left, right) => {
            selected_obligation_is_stated(assumptions, left)
                && selected_obligation_is_stated(assumptions, right)
        }
        _ => false,
    }
}

pub(in crate::kernel) fn append_required_proof_obligations(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    new_obligations: &[ProofObligation],
) {
    for obligation in new_obligations {
        insert_required_obligation(
            ObligationPolicy::VerificationCondition,
            obligations,
            assumptions,
            obligation.proposition().clone(),
            obligation.context(),
            obligation.shared_introductions(),
            obligation.call_requirement_site(),
            obligation.statement_entry_required,
            obligation.live_view_write,
        );
    }
}

pub(in crate::kernel) fn append_required_proof_obligations_without_search(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    new_obligations: &[ProofObligation],
) {
    for obligation in new_obligations {
        insert_required_obligation(
            ObligationPolicy::WithoutSearch,
            obligations,
            assumptions,
            obligation.proposition().clone(),
            obligation.context(),
            obligation.shared_introductions(),
            obligation.call_requirement_site(),
            obligation.statement_entry_required,
            obligation.live_view_write,
        );
    }
}

pub(in crate::kernel) fn append_required_proof_obligations_under_path_context(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    new_obligations: &[ProofObligation],
    facts: &(impl ExecutionFactSource + ?Sized),
    context_obligations: &[ProofObligation],
) {
    for obligation in new_obligations {
        // This wrap adds head nodes in front of the obligation, so the
        // record it carries forward is the new guards followed by the chain
        // already recorded for the proposition underneath them.
        let (proposition, guards) = wrap_path_context_with_introductions(
            obligation.proposition().clone(),
            facts,
            context_obligations,
        );
        let introductions = obligation.introductions().map(|recorded| {
            let mut introductions = guards.clone();
            introductions.extend(recorded.iter().cloned());
            std::sync::Arc::new(introductions)
        });
        insert_required_obligation(
            ObligationPolicy::VerificationCondition,
            obligations,
            assumptions,
            proposition,
            obligation.context(),
            introductions.as_ref(),
            obligation.call_requirement_site(),
            obligation.statement_entry_required,
            obligation.live_view_write,
        );
    }
}

pub(in crate::kernel) fn add_condition_obligation(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    condition: crate::kernel::StoredConditionTerm,
    value: bool,
    context: Option<&str>,
) -> Option<()> {
    if assumptions.proves_exact(&Proposition::condition_is(condition.clone(), value)) {
        return Some(());
    }
    if assumptions.proves_exact(&Proposition::condition_is(condition.clone(), !value)) {
        return None;
    }
    if let Some(known) = PureFactContext::decide_intrinsic_operand(condition.producer_view()) {
        return (known == value).then_some(());
    }
    if !assumptions.should_defer_non_exact_condition_reasoning()
        && let Some(known) = assumptions.decide_boolean_operand(condition.producer_view())
    {
        return (known == value).then_some(());
    }

    if let Some(existing) = obligations
        .iter()
        .filter_map(|obligation| match obligation.proposition() {
            Proposition::ConditionIs(existing_condition, existing_value)
                if existing_condition == &condition =>
            {
                Some(*existing_value)
            }
            _ => None,
        })
        .next()
    {
        return (existing == value).then_some(());
    }

    let obligation = ProofObligation::new(Proposition::condition_is(condition, value));
    obligations.push(match context {
        Some(context) => obligation.with_context(context),
        None => obligation,
    });
    Some(())
}

pub(in crate::kernel) fn merge_obligations(
    left: &[ProofObligation],
    right: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<Vec<ProofObligation>> {
    merge_obligations_with_changes(left, right, assumptions).map(|(obligations, _)| obligations)
}

fn merge_obligations_with_changes(
    left: &[ProofObligation],
    right: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(Vec<ProofObligation>, Vec<usize>)> {
    let mut obligations = left.to_vec();
    let mut changed = Vec::new();
    for obligation in right {
        if obligation.is_assumable() {
            // `right` was produced while executing under the complete left
            // path context. Preserve its path guard without asking the
            // general prover to reconsider it against an older memory
            // state. Exact and intrinsic contradictions still reject the
            // merge; non-exact cross-state reasoning cannot erase a path
            // that the executor just certified as possible.
            if assumptions.proves_exact(obligation.proposition()) {
                continue;
            }
            if let Some(index) = obligations
                .iter()
                .position(|existing| existing.proposition() == obligation.proposition())
            {
                let existing = &mut obligations[index];
                match (
                    existing.call_requirement_site(),
                    obligation.call_requirement_site(),
                ) {
                    (None, Some(_)) => {
                        // Replace the complete tuple, preserving the incoming
                        // source's context, introductions, and kind.
                        *existing = obligation.clone();
                        changed.push(index);
                        continue;
                    }
                    (Some(_), None) | (None, None) => continue,
                    (Some(existing), Some(incoming)) if existing.as_ref() == incoming.as_ref() => {
                        continue;
                    }
                    (Some(_), Some(_)) => {
                        // Distinct source carriers remain finite alternatives.
                    }
                }
            }
            if let Proposition::ConditionIs(condition, value) = obligation.proposition()
                && (assumptions
                    .proves_exact(&Proposition::condition_is(condition.clone(), !*value))
                    || PureFactContext::decide_intrinsic_operand(condition.producer_view())
                        .is_some_and(|known| known != *value)
                    || obligations.iter().any(|existing| {
                        matches!(
                            existing.proposition(),
                            Proposition::ConditionIs(existing_condition, existing_value)
                                if existing_condition == condition && existing_value != value
                        )
                    }))
            {
                return None;
            }
            changed.push(obligations.len());
            obligations.push(obligation.clone());
        } else {
            // Preserve mandatory conditions as mandatory across composition.
            // Rebuilding with `ProofObligation::new` would make an unresolved
            // condition available as an assumption to later evaluation.
            changed.push(obligations.len());
            obligations.push(obligation.clone());
        }
    }
    Some((obligations, changed))
}

pub(in crate::kernel) fn merge_facts(
    left: &(impl ExecutionFactSource + ?Sized),
    right: &(impl ExecutionFactSource + ?Sized),
    assumptions: &PureFactContext,
) -> Option<ExecutionFacts> {
    merge_facts_with_changes(left, right, assumptions).map(|(facts, _)| facts)
}

fn merge_facts_with_changes(
    left: &(impl ExecutionFactSource + ?Sized),
    right: &(impl ExecutionFactSource + ?Sized),
    assumptions: &PureFactContext,
) -> Option<(ExecutionFacts, Vec<usize>)> {
    let mut changed = Vec::new();
    let prefix = left.persistent_facts();
    let suffix = right.persistent_facts();
    let mut facts = prefix.clone();
    let mut share_append = true;
    let mut appended = Vec::new();
    for (source_index, fact) in suffix.iter().enumerate() {
        let before = facts.len();
        // A certified fact is output of the checked producer, not a condition
        // selecting this path. Retain its record directly, including repeated
        // propositions with distinct producer metadata. Rechecking its truth
        // or finding a slot to overwrite scans the shared prefix and can lose
        // evidence the producer supplied. Logical deduplication belongs to the
        // receiving fact context; this stream keeps producer occurrences.
        if fact.is_certified() {
            crate::instrumentation::record_deterministic_work(1);
            facts.push(fact.clone());
            appended.push(source_index);
            changed.push(before);
            continue;
        }
        add_path_fact_with_visibility(
            &mut facts,
            assumptions,
            fact.proposition().clone(),
            fact.is_public(),
        )?;
        if facts.len() == before + 1 {
            share_append &= &facts[before] == fact;
            appended.push(source_index);
            changed.push(before);
        }
    }
    if share_append {
        // Validation may suppress redundant right facts, but it did not
        // change the prefix or normalize an appended fact. Retain the source
        // objects for the accepted delta instead of validation scratch copies.
        let mut combined = prefix;
        let accepted = suffix.selected(&appended);
        combined.extend_shared(&accepted);
        combined.retain_validated_membership(&facts);
        Some((combined, changed))
    } else {
        Some((facts, changed))
    }
}

pub(in crate::kernel) fn merge_execution_pure_facts_and_obligations(
    left_facts: &(impl ExecutionFactSource + ?Sized),
    left_obligations: &[ProofObligation],
    right_facts: &(impl ExecutionFactSource + ?Sized),
    right_obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(ExecutionFacts, Vec<ProofObligation>)> {
    merge_execution_pure_facts_and_obligations_in(
        left_facts,
        left_obligations,
        right_facts,
        right_obligations,
        assumptions,
        None,
    )
}

/// [`merge_execution_pure_facts_and_obligations`] for a caller that already
/// built the left fragment's path context,
/// `assumptions_with_path_context(assumptions, left_facts, left_obligations)`,
/// to execute the right fragment under: the merge rechecks against that same
/// context, so building it again is the same work twice.
pub(in crate::kernel) fn merge_execution_pure_facts_and_obligations_under(
    left_facts: &(impl ExecutionFactSource + ?Sized),
    left_obligations: &[ProofObligation],
    right_facts: &(impl ExecutionFactSource + ?Sized),
    right_obligations: &[ProofObligation],
    assumptions: &PureFactContext,
    prefix_assumptions: &PureFactContext,
) -> Option<(ExecutionFacts, Vec<ProofObligation>)> {
    merge_execution_pure_facts_and_obligations_in(
        left_facts,
        left_obligations,
        right_facts,
        right_obligations,
        assumptions,
        Some(prefix_assumptions),
    )
}

fn merge_execution_pure_facts_and_obligations_in(
    left_facts: &(impl ExecutionFactSource + ?Sized),
    left_obligations: &[ProofObligation],
    right_facts: &(impl ExecutionFactSource + ?Sized),
    right_obligations: &[ProofObligation],
    assumptions: &PureFactContext,
    prefix_assumptions: Option<&PureFactContext>,
) -> Option<(ExecutionFacts, Vec<ProofObligation>)> {
    let facts = merge_facts(left_facts, right_facts, assumptions)?;
    // The right fragment was executed under the left fragment's path
    // context. Recheck its assumable obligations against that same context,
    // not against the older base assumptions. In particular, a verified call
    // can change a field that an entry-state branch constrained; checking a
    // post-call load guard against only the entry state can incorrectly
    // discard a valid successor path. Only an assumable obligation reads the
    // context, so a right fragment without one builds none.
    let built;
    let prefix_assumptions = match prefix_assumptions {
        Some(prefix_assumptions) => prefix_assumptions,
        None if right_obligations.iter().any(ProofObligation::is_assumable) => {
            built = assumptions_with_path_context(assumptions, left_facts, left_obligations);
            &built
        }
        None => assumptions,
    };
    let obligations = merge_obligations(left_obligations, right_obligations, prefix_assumptions)?;
    Some((facts, obligations))
}

/// A canonical merge and the context of its assumable members. Changed
/// positions include replacements of complete source-bearing tuples, not just
/// appended positions. Mandatory obligations are retained but never assumed.
pub(in crate::kernel) struct PreparedExecutionPath {
    pub facts: ExecutionFacts,
    pub obligations: Vec<ProofObligation>,
    pub assumptions: PureFactContext,
    pub changed_obligations: Vec<usize>,
}

/// Compose a pure lowering fragment under its already prepared left context.
/// The caller retains that persistent context between declarations, rather
/// than rebuilding every earlier fact and member at each declaration.
pub(in crate::kernel) fn merge_prepared_execution_path(
    left_facts: &ExecutionFacts,
    left_obligations: &[ProofObligation],
    right_facts: &ExecutionFacts,
    right_obligations: &[ProofObligation],
    base: &PureFactContext,
    prepared: &PureFactContext,
    effective: &PureFactContext,
) -> Option<PreparedExecutionPath> {
    merge_prepared_execution_path_under(
        left_facts,
        left_obligations,
        right_facts,
        right_obligations,
        base,
        prepared,
        [effective, effective],
    )
}

/// [`merge_prepared_execution_path`] for a caller whose facts and obligations
/// are checked against different contexts: `checked` holds the facts' context
/// and then the obligations'.
pub(in crate::kernel) fn merge_prepared_execution_path_under(
    left_facts: &ExecutionFacts,
    left_obligations: &[ProofObligation],
    right_facts: &ExecutionFacts,
    right_obligations: &[ProofObligation],
    base: &PureFactContext,
    prepared: &PureFactContext,
    checked: [&PureFactContext; 2],
) -> Option<PreparedExecutionPath> {
    let (facts, mut changed_facts) = merge_facts_with_changes(left_facts, right_facts, checked[0])?;
    let (obligations, mut changed_obligations) =
        merge_obligations_with_changes(left_obligations, right_obligations, checked[1])?;
    changed_facts.sort_unstable();
    changed_facts.dedup();
    changed_obligations.sort_unstable();
    changed_obligations.dedup();
    // Invariant reading is pure. Keep the general merge's ordering if this
    // helper is later used with an effect-bearing fragment: post-effect facts
    // can supersede an entry-state condition, unlike a pure monotone extension.
    let assumptions = if right_facts
        .iter()
        .any(|fact| fact.certified_store_data().is_some())
    {
        assumptions_with_path_context(base, &facts, &obligations)
    } else {
        count_context_rebuild_entries(changed_facts.len() + changed_obligations.len());
        let mut context = prepared.clone();
        for index in changed_facts {
            context = context.assume_execution_pure_fact(&facts[index]);
        }
        let preparing_written_domains = base.retains_written_statement_domains();
        for &index in &changed_obligations {
            if path_context_assumes(&obligations[index], preparing_written_domains) {
                context = context.assume_proposition(obligations[index].proposition().clone());
            }
        }
        context
    };
    Some(PreparedExecutionPath {
        facts,
        obligations,
        assumptions,
        changed_obligations,
    })
}

pub(in crate::kernel) fn decide_stored_with_facts(
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    condition: &StoredConditionTerm,
) -> Option<bool> {
    let view = condition.producer_view();
    // A constant decides itself. Asking the facts would let a contradictory
    // context prove the opposite truth and discard the real outcome.
    if let Some(value) = view.constant() {
        return Some(value);
    }
    if view.overflow().is_some() {
        return decide_overflow_with_facts(assumptions, facts, condition);
    }
    if view.comparison().is_some() {
        return decide_machine_comparison_with_facts(assumptions, facts, condition);
    }
    if let Some(written) = condition.is_pointer_equality().then_some(condition) {
        return decide_with_facts(assumptions, facts, written);
    }
    if view.is_integer_comparison()
        && let Some(value) = assumptions.known_stored_condition_value(condition)
    {
        return Some(value);
    }
    [true, false]
        .into_iter()
        .find(|value| {
            assumptions.proves_exact(&Proposition::condition_is(condition.clone(), *value))
        })
        .or_else(|| {
            // A comparison of promoted integers can name an existing guard on
            // the original machine word. Check that exact guard at its polarity.
            let order =
                crate::kernel::machine_integer::comparison::native_comparison_view(view, true)?;
            let (reading, truth) = order.retained_condition();
            assumptions
                .known_stored_condition_value(&reading)
                .or_else(|| {
                    facts.fact_iter().find_map(|fact| match fact.proposition() {
                        Proposition::ConditionIs(existing, value) if existing == &reading => {
                            Some(*value)
                        }
                        _ => None,
                    })
                })
                .map(|value| value == truth)
        })
        .or_else(|| PureFactContext::decide_intrinsic_operand(view))
        .or_else(|| {
            facts.fact_iter().find_map(|fact| match fact.proposition() {
                Proposition::ConditionIs(existing, truth) if existing == condition => Some(*truth),
                source if view.is_integer_comparison() => {
                    [true, false].into_iter().find(|&truth| {
                        crate::kernel::assumptions::observation_comparisons::same_comparison(
                            view, truth, source,
                        )
                    })
                }
                _ => None,
            })
        })
        .or_else(|| {
            crate::kernel::machine_integer::comparison::native_comparison_view(view, true)?;
            let graph = assumptions.condition_difference_graph();
            let mut extra = facts
                .fact_iter()
                .filter_map(|fact| match fact.proposition() {
                    Proposition::ConditionIs(field, truth) => Some((field, *truth)),
                    _ => None,
                })
                .peekable();
            if extra.peek().is_none() {
                return graph.decide_stored(condition);
            }
            let mut graph = graph.clone();
            for (field, truth) in extra {
                graph.assume_stored_condition(field, truth);
            }
            graph.decide_stored(condition)
        })
}

fn decide_machine_comparison_with_facts(
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    condition: &StoredConditionTerm,
) -> Option<bool> {
    let view = condition.producer_view();
    [true, false]
        .into_iter()
        .find(|value| {
            assumptions.proves_exact(&Proposition::condition_is(condition.clone(), *value))
        })
        .or_else(|| {
            let order =
                crate::kernel::machine_integer::comparison::native_comparison_view(view, true)?;
            let (reading, truth) = order.retained_condition();
            if reading == *condition {
                return None;
            }
            decide_stored_with_facts(assumptions, facts, &reading).map(|value| value == truth)
        })
        .or_else(|| PureFactContext::decide_intrinsic_operand(view))
        .or_else(|| assumptions.known_stored_condition_value(condition))
        .or_else(|| {
            facts.fact_iter().find_map(|fact| match fact.proposition() {
                Proposition::ConditionIs(existing, truth) if existing == condition => Some(*truth),
                source => [true, false].into_iter().find(|truth| {
                    crate::kernel::assumptions::observation_comparisons::same_comparison(
                        view, *truth, source,
                    )
                }),
            })
        })
        .or_else(|| {
            assumptions.stored_difference_decision_with_graph(condition, || {
                difference_graph_with_path_facts(assumptions, facts)
            })
        })
        .or_else(|| {
            let mut path_facts = facts.fact_iter().peekable();
            path_facts.peek()?;
            let with_aliases = matches!(
                view.comparison(),
                Some((MachineIntegerType::Int64, CompareRelation::Equal, [left, right]))
                    if left.integer_address().is_some() && right.integer_address().is_some()
            );
            let base = if !assumptions.should_defer_non_exact_condition_reasoning() || with_aliases
            {
                assumptions.clone()
            } else {
                PureFactContext::new()
            };
            let merged = path_facts.fold(base, |context, fact| {
                context.assume_proposition(fact.proposition().clone())
            });
            merged.stored_difference_decision(condition)
        })
}

/// Whether an operation on 64-bit words overflows, when the facts make each of
/// its operands a constant.
fn known_constants_overflow(
    assumptions: &PureFactContext,
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    if format.bits() != 64 {
        return None;
    }
    let [left, right] = operands.map(|operand| {
        let bits = assumptions.equality_graph.uint64_constant_view(operand)?;
        Some(KernelTerm::machine_word(format, bits.into()))
    });
    let condition = StoredConditionTerm::machine_overflows_views(
        format,
        operation,
        [&left?, &right?].map(MachineOperandView::Shared),
    );
    PureFactContext::decide_intrinsic_operand(condition.producer_view())
}

fn decide_overflow_with_facts(
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    condition: &StoredConditionTerm,
) -> Option<bool> {
    let view = condition.producer_view();
    let (format, operation, operands) = view.overflow()?;
    [true, false]
        .into_iter()
        .find(|value| {
            assumptions.proves_exact(&Proposition::condition_is(condition.clone(), *value))
        })
        .or_else(|| PureFactContext::decide_intrinsic_operand(view))
        .or_else(|| assumptions.known_overflow_as_written(condition, format, operation, operands))
        .or_else(|| known_constants_overflow(assumptions, format, operation, operands))
        .or_else(|| {
            facts.fact_iter().find_map(|fact| match fact.proposition() {
                Proposition::ConditionIs(existing, value)
                    if existing.producer_view().overflow().is_some()
                        && existing.producer_view().syntax_equal(view) =>
                {
                    Some(*value)
                }
                _ => None,
            })
        })
        .or_else(|| {
            let graph = difference_graph_with_path_facts(assumptions, facts);
            assumptions.fast_overflow_on_graph(&graph, format, operation, operands)
        })
        .or_else(|| {
            let mut path_facts = facts.fact_iter().peekable();
            path_facts.peek()?;
            let base = if assumptions.should_defer_non_exact_condition_reasoning() {
                PureFactContext::new()
            } else {
                assumptions.clone()
            };
            let merged = path_facts.fold(base, |context, fact| {
                context.assume_proposition(fact.proposition().clone())
            });
            merged.fast_overflow_decision(view)
        })
}

fn difference_graph_with_path_facts<'a>(
    assumptions: &'a PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
) -> std::borrow::Cow<'a, crate::kernel::difference_graph::DifferenceGraph> {
    let mut graph = std::borrow::Cow::Borrowed(assumptions.condition_difference_graph());
    for fact in facts.fact_iter() {
        let Proposition::ConditionIs(field, value) = fact.proposition() else {
            continue;
        };
        if let Some((format, operation, operands)) = field.producer_view().overflow() {
            graph
                .to_mut()
                .assume_overflow_operands(format, operation, operands, *value);
        } else if field.producer_view().comparison().is_some()
            || field.is_pointer_equality().then_some(field).is_some()
        {
            graph.to_mut().assume_stored_condition(field, *value);
        }
    }
    graph
}

pub(in crate::kernel) fn decide_with_facts(
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    condition: &StoredConditionTerm,
) -> Option<bool> {
    [true, false]
        .into_iter()
        .find(|value| {
            assumptions.proves_exact(&Proposition::condition_is(condition.clone(), *value))
        })
        .or_else(|| {
            // Exact observations retain their operands while selecting the
            // comparison reading. Recurse only when that reading changes the
            // condition, keeping execution's bounded query and cycle boundary.
            let view = crate::kernel::machine_integer::comparison::native_comparison_view(
                condition.operand_view(),
                true,
            )?;
            let (reading, truth) = view.retained_condition();
            if reading == *condition {
                return None;
            }
            decide_stored_with_facts(assumptions, facts, &reading).map(|value| value == truth)
        })
        .or_else(|| PureFactContext::decide_intrinsically(condition))
        .or_else(|| assumptions.known_condition_value(condition))
        .or_else(|| {
            // Direct path facts use the same retained comparison identity as
            // the context's exact index. Select an existing source before
            // constructing a difference graph; no operand is materialized.
            facts.fact_iter().find_map(|fact| match fact.proposition() {
                Proposition::ConditionIs(existing, value)
                    if existing.producer_view().overflow().is_none()
                        && existing.is_pointer_equality().then_some(existing)
                            == Some(condition) =>
                {
                    Some(*value)
                }
                source => [true, false].into_iter().find(|truth| {
                    crate::kernel::assumptions::observation_comparisons::same_comparison(
                        condition, *truth, source,
                    )
                }),
            })
        })
        .or_else(|| {
            assumptions.difference_decision_with_graph(condition, || {
                difference_graph_with_path_facts(assumptions, facts)
            })
        })
        .or_else(|| {
            // With no path facts, the preceding context and intrinsic queries
            // already covered both possible bases. Rebuilding an empty graph
            // here would discard their prefix work on every unresolved guard.
            let mut path_facts = facts.fact_iter().peekable();
            path_facts.peek()?;
            let merged = path_facts.fold(
                if !assumptions.should_defer_non_exact_condition_reasoning() {
                    assumptions.clone()
                } else {
                    PureFactContext::new()
                },
                |assumptions, fact| assumptions.assume_proposition(fact.proposition().clone()),
            );
            // A composition a comparison assumed as a path fact is read by
            // the keyed pointer rules there.
            merged.difference_decision(condition, &[])
        })
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static CONTEXT_REBUILD_ENTRIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static CONTRACT_PATH_CONTEXT_ENTRIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn record_contract_path_context_entries(entries: usize) {
    CONTRACT_PATH_CONTEXT_ENTRIES.with(|count| count.set(count.get() + entries));
}

#[cfg(any(test, feature = "test-support"))]
pub fn contract_path_context_entries() -> usize {
    CONTRACT_PATH_CONTEXT_ENTRIES.with(std::cell::Cell::get)
}

/// Counts, in test builds, the entries a fact context built from a list
/// assumes (`assumptions_with_path_context`, `assumptions_with_propositions`,
/// `PropositionSource::pure_context`, `PureFactStore::from_ordered`, and the
/// contexts a `PureFactList` extends). The work itself is charged where
/// every context is built, one unit per fact
/// (`PureFactContext::assume_proposition`), so a caller that rebuilds a
/// context from a growing list once per item shows as quadratic work; this
/// count lets a scaling regression pin the builds alone.
pub(crate) fn count_context_rebuild_entries(_entries: usize) {
    #[cfg(any(test, feature = "test-support"))]
    record_context_entries_for_tests(_entries);
}

#[cfg(any(test, feature = "test-support"))]
fn record_context_entries_for_tests(entries: usize) {
    CONTEXT_REBUILD_ENTRIES.with(|count| count.set(count.get() + entries));
}

/// The context entries built so far on this thread, charged or not.
#[cfg(any(test, feature = "test-support"))]
pub fn context_rebuild_entries() -> usize {
    CONTEXT_REBUILD_ENTRIES.with(std::cell::Cell::get)
}

/// Whether a path context assumes `obligation`: an assumable one, or a source
/// domain a written statement's private candidate has already recorded.
fn path_context_assumes(obligation: &ProofObligation, preparing_written_domains: bool) -> bool {
    obligation.is_assumable()
        || (preparing_written_domains
            && obligation.requires_statement_entry()
            && obligation.call_requirement_site().is_none())
}

pub(in crate::kernel) fn assumptions_with_path_context(
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    obligations: &[ProofObligation],
) -> PureFactContext {
    count_context_rebuild_entries(facts.len() + obligations.len());
    let mut assumptions = assumptions.clone();
    for fact in facts.fact_iter() {
        assumptions = assumptions.assume_execution_pure_fact(fact);
    }
    // A written statement's private candidate can use the source domains
    // it has already recorded. They remain obligations and the statement
    // driver checks them against its original frontier before publishing it.
    let preparing_written_domains = assumptions.retains_written_statement_domains();
    for obligation in obligations {
        if path_context_assumes(obligation, preparing_written_domains) {
            assumptions = assumptions.assume_proposition(obligation.proposition().clone());
        }
    }
    assumptions
}

pub(in crate::kernel) fn assumptions_with_propositions(
    assumptions: &PureFactContext,
    propositions: &[Proposition],
) -> PureFactContext {
    count_context_rebuild_entries(propositions.len());
    let mut assumptions = assumptions.clone();
    for proposition in propositions {
        assumptions = assumptions.assume_proposition(proposition.clone());
    }
    assumptions
}

#[cfg(test)]
mod sequence_equality_tests {
    use super::*;

    fn singleton(value: u32) -> SequenceTerm {
        SequenceTerm::fixture(
            Some(ProgramType::Int32),
            SequenceTermNode::Literal(vec![crate::kernel::api::int32(value)].into()),
        )
    }

    fn concatenate(left: SequenceTerm, right: SequenceTerm) -> SequenceTerm {
        SequenceTerm::fixture(
            Some(ProgramType::Int32),
            SequenceTermNode::Concat(left, right),
        )
    }

    #[test]
    fn associative_sequence_equality_is_iterative_across_rope_shapes() {
        for size in [8u32, 64, 512] {
            let mut left_associated = singleton(0);
            for value in 1..size {
                left_associated = concatenate(left_associated, singleton(value));
            }

            let mut right_associated = singleton(size - 1);
            for value in (0..size - 1).rev() {
                right_associated = concatenate(singleton(value), right_associated);
            }

            assert!(solve_builtin_prop(&Proposition::Equal(
                Term::Sequence(left_associated),
                Term::Sequence(right_associated),
            )));
        }
    }
}

#[cfg(test)]
mod mandatory_integer_obligation_tests {
    use super::*;

    #[test]
    fn bare_word_order_obligation_uses_its_stored_comparison() {
        let _session = crate::kernel::VerificationSession::enter();
        let word = crate::kernel::test_terms::int32_variable(991_205);
        let condition = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [&word, &word].map(MachineOperandView::Shared),
        );
        let assumptions = PureFactContext::new();
        assert!(bare_condition_is_decided(
            &assumptions,
            &Proposition::condition_is(condition.clone(), true),
        ));
        assert!(!bare_condition_is_decided(
            &assumptions,
            &Proposition::condition_is(condition.clone(), false),
        ));
    }

    #[test]
    fn bare_wide_equality_obligation_keeps_its_graph_shortcut() {
        let _session = crate::kernel::VerificationSession::enter();
        let variables = |format| {
            [991_206, 991_207]
                .map(|id| crate::kernel::test_terms::machine_variable(format, Variable(id)))
        };
        let equality = |format| {
            let [left, right] = variables(format);
            StoredConditionTerm::written_machine_comparison_with_raw_reads(
                format,
                CompareRelation::Equal,
                [&left, &right].map(MachineOperandView::Shared),
            )
        };
        let [left, right] = variables(MachineIntegerType::UInt64);
        let signed = equality(MachineIntegerType::Int64);
        assert!(call_input_equality_needs_indexed_evidence(&signed));
        assert!(!call_input_equality_needs_indexed_evidence(&equality(
            MachineIntegerType::UInt64
        )));
        let mut assumptions = PureFactContext::new();
        assumptions
            .equality_graph
            .add_uint64_equality(&left, &right);

        assert!(bare_condition_is_decided(
            &assumptions,
            &Proposition::condition_is(signed.clone(), true),
        ));

        assert!(!bare_condition_is_decided(
            &assumptions,
            &Proposition::condition_is(signed.clone(), false),
        ));
    }

    fn call_source(interface: &str, ordinal: usize) -> std::sync::Arc<CallRequirementSource> {
        std::sync::Arc::new(CallRequirementSource::new(
            std::sync::Arc::new(CallRequirementSite::for_requirement(
                "callee",
                interface,
                0,
                &[],
                &SymbolicMemory::new(),
            )),
            ordinal,
            Some(ordinal),
            true,
            None,
        ))
    }

    #[test]
    fn required_obligation_append_variants_preserve_call_source_and_reject_conflicts() {
        let proposition = Proposition::Predicate {
            name: "required".to_string(),
            arguments: vec![],
        };
        let source = call_source("selected", 0);
        let required = ProofObligation::verification_condition(proposition.clone())
            .with_call_requirement_site(source.clone());
        let assumptions = PureFactContext::new();

        let appenders: [fn(&mut Vec<ProofObligation>, &PureFactContext, &[ProofObligation]); 2] = [
            append_required_proof_obligations,
            append_required_proof_obligations_without_search,
        ];
        for append in appenders {
            let mut obligations = Vec::new();
            append(
                &mut obligations,
                &assumptions,
                std::slice::from_ref(&required),
            );
            assert!(std::sync::Arc::ptr_eq(
                obligations[0]
                    .call_requirement_site()
                    .expect("append preserves call source"),
                &source
            ));
        }

        let mut under_path = Vec::new();
        append_required_proof_obligations_under_path_context(
            &mut under_path,
            &assumptions,
            std::slice::from_ref(&required),
            &[],
            &[],
        );
        assert!(under_path[0].call_requirement_site().is_some());

        let conflicting = ProofObligation::verification_condition(proposition.clone())
            .with_call_requirement_site(call_source("other", 0));
        append_required_proof_obligations(
            &mut under_path,
            &assumptions,
            std::slice::from_ref(&conflicting),
        );
        assert!(
            under_path[0].call_requirement_site().is_some()
                && under_path[1].call_requirement_site().is_some(),
            "conflicting duplicate call sites must remain source-bearing"
        );
        assert_eq!(under_path.len(), 2);

        let same_site_different_ordinal = ProofObligation::verification_condition(proposition)
            .with_call_requirement_site(call_source("selected", 1));
        append_required_proof_obligations(
            &mut under_path,
            &assumptions,
            std::slice::from_ref(&same_site_different_ordinal),
        );
        assert_eq!(under_path.len(), 3);
        assert!(under_path[2].call_requirement_site().is_some());

        let carrierless_duplicate =
            ProofObligation::verification_condition(Proposition::Predicate {
                name: "required".to_string(),
                arguments: vec![],
            });
        append_required_proof_obligations(
            &mut under_path,
            &assumptions,
            std::slice::from_ref(&carrierless_duplicate),
        );
        assert_eq!(under_path.len(), 3);
        assert!(
            under_path
                .iter()
                .all(|obligation| obligation.call_requirement_site().is_some())
        );

        let tuple_proposition = Proposition::Predicate {
            name: "tuple".to_string(),
            arguments: vec![],
        };
        let incoming_introductions =
            std::sync::Arc::new(vec![LoweringIntroduction::WrittenNegation]);
        let incoming_source = call_source("incoming", 2);
        let mut tuple_obligations = vec![
            ProofObligation::verification_condition(tuple_proposition.clone())
                .with_context("old context")
                .with_introductions(vec![LoweringIntroduction::PathFactGuard]),
        ];
        insert_required_obligation(
            ObligationPolicy::VerificationCondition,
            &mut tuple_obligations,
            &assumptions,
            tuple_proposition,
            Some("incoming context"),
            Some(&incoming_introductions),
            Some(&incoming_source),
            false,
            false,
        );
        assert_eq!(tuple_obligations.len(), 1);
        assert_eq!(
            tuple_obligations[0].context.as_deref(),
            Some("incoming context")
        );
        assert_eq!(
            tuple_obligations[0].introductions.as_deref(),
            Some(incoming_introductions.as_ref())
        );
        assert!(std::sync::Arc::ptr_eq(
            tuple_obligations[0]
                .call_requirement_site()
                .expect("replacement keeps incoming source"),
            &incoming_source
        ));
    }

    // A cached path must retain canonical source metadata and must not turn
    // an unresolved verification condition into a fact for the next member.
    #[test]
    fn prepared_path_delta_matches_fresh_context_with_retained_producer_records() {
        let predicate = |name: &str| Proposition::Predicate {
            name: name.to_string(),
            arguments: vec![],
        };
        let old_fact = ExecutionPureFact::new(predicate("old fact"));
        let upgraded = ExecutionPureFact::certified(old_fact.proposition().clone());
        let new_fact = ExecutionPureFact::new(predicate("new fact"));
        let left_facts = ExecutionFacts::from(vec![old_fact]);
        let right_facts = ExecutionFacts::from(vec![upgraded.clone(), new_fact.clone()]);
        let mandatory = ProofObligation::verification_condition(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        ))
        .with_context("still owed");
        let replaceable = ProofObligation::verification_condition(predicate("replacement"))
            .with_context("old source")
            .with_introductions(vec![LoweringIntroduction::PathFactGuard]);
        let source = call_source("incoming", 2);
        let incoming = ProofObligation::new(predicate("replacement"))
            .with_context("incoming source")
            .with_introductions(vec![LoweringIntroduction::WrittenNegation])
            .with_call_requirement_site(source.clone());
        let left_obligations = vec![replaceable, mandatory.clone()];
        let right_obligations = vec![incoming.clone(), mandatory.clone()];
        let base = PureFactContext::new();
        let prepared = assumptions_with_path_context(&base, &left_facts, &left_obligations);
        let effective = prepared
            .clone()
            .defer_non_exact_condition_reasoning()
            .defer_non_exact_loadability_obligations();
        let merged = merge_prepared_execution_path(
            &left_facts,
            &left_obligations,
            &right_facts,
            &right_obligations,
            &base,
            &prepared,
            &effective,
        )
        .unwrap();
        let (fresh_facts, fresh_obligations) = merge_execution_pure_facts_and_obligations(
            &left_facts,
            &left_obligations,
            &right_facts,
            &right_obligations,
            &effective,
        )
        .unwrap();
        assert_eq!(merged.facts, fresh_facts);
        assert_eq!(merged.facts.len(), 3);
        assert_eq!(merged.facts[0], left_facts[0]);
        assert_eq!(merged.facts[1], upgraded);
        assert_eq!(merged.facts[2], new_fact);
        assert_eq!(merged.obligations, fresh_obligations);
        assert_eq!(merged.changed_obligations, vec![0, 2]);
        assert_eq!(
            merged.obligations[0].introductions(),
            incoming.introductions()
        );
        assert!(std::sync::Arc::ptr_eq(
            merged.obligations[0].call_requirement_site().unwrap(),
            &source
        ));
        assert_eq!(
            merged.assumptions,
            assumptions_with_path_context(&base, &fresh_facts, &fresh_obligations)
        );
        assert!(!merged.assumptions.proves_exact(mandatory.proposition()));
        assert!(merged.assumptions.proves_exact(incoming.proposition()));
    }

    #[test]
    fn prepared_path_effect_fragment_keeps_fresh_rebuild_ordering() {
        let condition = crate::kernel::test_terms::conditions::int32_equal(
            crate::kernel::test_terms::int32_variable(912_347),
            crate::kernel::test_terms::int32_literal(3),
        );
        let base = PureFactContext::new();
        let left = vec![ProofObligation::condition(condition.clone(), true)];
        let prepared = assumptions_with_path_context(&base, &[], &left);
        let memory = SymbolicMemory::new();
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let value = crate::kernel::test_terms::int32_literal_value(1);
        let after = memory.clone().store(pointer.clone(), value.clone());
        let right = ExecutionFacts::from(vec![
            ExecutionPureFact::certified_store(
                memory,
                crate::kernel::ProgramPoint::of_memory(&after),
                pointer,
                value,
                None,
            ),
            ExecutionPureFact::certified(Proposition::condition_is(condition, false)),
        ]);
        let merged = merge_prepared_execution_path(
            &ExecutionFacts::new(),
            &left,
            &right,
            &[],
            &base,
            &prepared,
            &prepared,
        )
        .unwrap();
        let (facts, obligations) = merge_execution_pure_facts_and_obligations(
            &ExecutionFacts::new(),
            &left,
            &right,
            &[],
            &prepared,
        )
        .unwrap();
        assert_eq!(merged.facts, facts);
        assert_eq!(merged.obligations, obligations);
        assert_eq!(
            merged.assumptions,
            assumptions_with_path_context(&base, &facts, &obligations)
        );
    }

    #[test]
    fn prepared_path_delta_rejects_a_conflicting_pure_successor() {
        let condition = crate::kernel::test_terms::conditions::int32_equal(
            crate::kernel::test_terms::int32_variable(912_345),
            crate::kernel::test_terms::int32_literal(3),
        );
        let base = PureFactContext::new();
        let left = vec![ProofObligation::condition(condition.clone(), true)];
        let prepared = assumptions_with_path_context(&base, &[], &left);
        let right = ExecutionFacts::from(vec![ExecutionPureFact::new(Proposition::condition_is(
            condition, false,
        ))]);
        assert!(
            merge_prepared_execution_path(
                &ExecutionFacts::new(),
                &left,
                &right,
                &[],
                &base,
                &prepared,
                &prepared,
            )
            .is_none()
        );
    }

    #[test]
    fn integer_conversion_obligation_merge_preserves_kind_and_context() {
        let proposition =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true);
        let required = ProofObligation::verification_condition(proposition.clone())
            .with_context("Integer argument definedness");
        let base = PureFactContext::new();
        for (left, right) in [
            (vec![required.clone()], vec![]),
            (vec![], vec![required.clone()]),
        ] {
            let merged = merge_obligations(&left, &right, &base).unwrap();
            assert_eq!(merged, vec![required.clone()]);
            let context = assumptions_with_path_context(&base, &[], &merged);
            assert!(!context.proves_exact(&proposition));
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/path_facts/mandatory_integer_obligation_tests.rs"
        );
    }
}

#[cfg(test)]
mod native_observation_guard_tests {
    use super::*;

    #[test]
    fn stored_execution_overflow_guard_uses_exact_path_facts_and_graph_bounds() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{conditions, int32_literal, int32_variable};
        let left = int32_variable(912_836);
        let right = int32_variable(912_837);
        let written = conditions::signed_subtract_overflows(left.clone(), right.clone());
        let reversed = conditions::signed_subtract_overflows(right, left.clone());
        let context = PureFactContext::new();
        let facts = ExecutionFacts::from(vec![ExecutionPureFact::new(Proposition::condition_is(
            written.clone(),
            true,
        ))]);
        assert_eq!(
            decide_stored_with_facts(&context, &facts, &written),
            Some(true)
        );
        assert_eq!(decide_stored_with_facts(&context, &facts, &reversed), None);

        let guard = conditions::signed_subtract_overflows(left.clone(), int32_literal(1));
        let nonnegative = conditions::signed_less_equal(int32_literal(0), left);
        let bounded = ExecutionFacts::from(vec![ExecutionPureFact::new(
            Proposition::condition_is(nonnegative, true),
        )]);
        assert_eq!(
            decide_stored_with_facts(&context, &bounded, &guard),
            Some(false)
        );
        assert_eq!(
            decide_stored_with_facts(&context, &ExecutionFacts::new(), &guard),
            None
        );
    }

    #[test]
    fn stored_execution_overflow_guard_retries_a_path_disjunction() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{conditions, int32_literal, int32_variable};
        let left = int32_variable(912_838);
        let right = int32_variable(912_839);
        let first = Proposition::condition_is(
            conditions::int32_equal(left.clone(), int32_literal(i32::MIN as u32)),
            false,
        );
        let second = Proposition::condition_is(
            conditions::int32_equal(right.clone(), int32_literal(u32::MAX)),
            false,
        );
        let facts = ExecutionFacts::from(vec![ExecutionPureFact::new(Proposition::Or(
            Box::new(first),
            Box::new(second),
        ))]);
        let guard = conditions::signed_divide_overflows(left, right);
        let context = PureFactContext::new();
        assert_eq!(
            decide_stored_with_facts(&context, &ExecutionFacts::new(), &guard),
            None
        );
        assert_eq!(
            decide_stored_with_facts(&context, &facts, &guard),
            Some(false)
        );
    }

    #[test]
    fn path_overflow_guard_reads_the_written_division_disjunction() {
        use crate::kernel::MachineOperandView;
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{conditions, int32_add, int32_literal, int32_variable};
        let left = int32_add(int32_variable(912_811), int32_variable(912_812));
        let right = int32_variable(912_813);
        let differs = |term, constant| {
            Proposition::condition_is(
                condition_for_operand_views(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [term, &int32_literal(constant)].map(MachineOperandView::Shared),
                ),
                false,
            )
        };
        let dividend = differs(&left, i32::MIN as u32);
        let divisor = differs(&right, u32::MAX);
        let guard = conditions::signed_divide_overflows(left, right);
        let empty = PureFactContext::new();
        assert_eq!(empty.fast_overflow_decision(guard.producer_view()), None);
        for (a, b) in [(dividend.clone(), divisor.clone()), (divisor, dividend)] {
            let context = empty
                .clone()
                .assume_proposition(Proposition::Or(Box::new(a), Box::new(b)));
            assert_eq!(
                context.fast_overflow_decision(guard.producer_view()),
                Some(false)
            );
        }
    }

    #[test]
    fn fast_overflow_guard_uses_aliases_only_in_the_selected_state() {
        use crate::kernel::{LoadKind, intern_memory};
        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new().with_block("alias-overflow", 8));
        let pointer = |id| {
            Address::new(
                "alias-overflow".into(),
                crate::kernel::test_terms::scale_int32(
                    crate::kernel::test_terms::int32_variable(id),
                    4,
                ),
            )
        };
        let [left, right] = [912_814, 912_815].map(pointer);
        let later = intern_memory(memory.memory().clone().store(
            right.clone(),
            crate::kernel::test_terms::int32_variable_value(912_816),
        ));
        let named = |memory: &crate::kernel::ProgramPoint, pointer: &Address| {
            crate::kernel::test_terms::int32_var(
                crate::kernel::eval::load_variable_for_cell_with_origin(
                    memory,
                    pointer,
                    LoadKind::Int32,
                    4,
                    memory,
                ),
            )
        };
        let left_named = named(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &left,
        );
        let right_named = named(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &right,
        );
        let later_named = named(
            &crate::kernel::ProgramPoint::starting_at(later.memory()),
            &right,
        );
        let alias =
            StoredConditionTerm::written_offset_equal(&left.offset.clone(), &right.offset.clone());
        let empty = PureFactContext::new();
        let context = empty.clone().assume_condition(alias.clone(), true);
        let guard = crate::kernel::test_terms::conditions::signed_subtract_overflows(
            left_named.clone(),
            right_named.clone(),
        );
        let changed = crate::kernel::test_terms::conditions::signed_subtract_overflows(
            left_named.clone(),
            later_named,
        );
        assert_eq!(empty.fast_overflow_decision(guard.producer_view()), None);
        assert_eq!(
            context.condition_difference_graph().decide_stored(&guard),
            None
        );
        assert_eq!(
            context.fast_overflow_decision(guard.producer_view()),
            Some(false)
        );
        assert_eq!(
            context.fast_overflow_decision(changed.producer_view()),
            None
        );
        let path = ExecutionFacts::from(vec![ExecutionPureFact::new(Proposition::condition_is(
            alias, true,
        ))]);
        assert_eq!(decide_stored_with_facts(&empty, &path, &guard), Some(false));
        assert_eq!(empty.fast_overflow_decision(guard.producer_view()), None);
    }

    #[test]
    fn explicit_obligations_reuse_selected_comparison_sources() {
        use crate::kernel::assumptions::{
            capture_implicit_consulted_premises, collect_consulted_premises,
        };
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        use crate::kernel::{KernelTermExport, MachineBinaryOp, MachineOperandView};
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS_32_64 {
            let variable = |id| crate::kernel::test_terms::machine_variable(format, Variable(id));
            let expression = crate::kernel::test_terms::binary(
                format,
                MachineBinaryOp::Add,
                variable(850_010),
                variable(850_011),
            );
            let right = variable(850_012);
            for relation in [
                CompareRelation::Equal,
                CompareRelation::LessThan,
                CompareRelation::GreaterEqual,
            ] {
                let native = crate::kernel::test_terms::conditions::compare(
                    format,
                    relation,
                    &expression,
                    &right,
                );
                let observed = condition_for_operand_views(
                    format,
                    relation,
                    [
                        MachineOperandView::Shared(&expression),
                        MachineOperandView::Shared(&right),
                    ],
                );
                for truth in [false, true] {
                    let source = Proposition::condition_is(native.clone(), truth);
                    let query = Proposition::condition_is(observed.clone(), truth);
                    let parent = PureFactContext::new();
                    let context = parent.clone().assume_proposition(source.clone());
                    let discharge = |context: &PureFactContext, query| {
                        let mut obligations = Vec::new();
                        add_required_proof_obligation_without_search(
                            &mut obligations,
                            context,
                            query,
                            None,
                            None,
                        );
                        obligations
                    };
                    let exports = KernelTermExport::machine_export_count();
                    let (obligations, used) = collect_consulted_premises(|| {
                        capture_implicit_consulted_premises(|| discharge(&context, query.clone()))
                    });
                    assert!(obligations.is_empty(), "{format:?} {relation:?} {truth}");
                    assert!(used.contains(&source));
                    assert!(!context.contains_assumed_exact(&query));
                    assert_eq!(discharge(&parent, query.clone()).len(), 1);
                    assert_eq!(
                        discharge(
                            &context.clone().retaining_required_obligations(),
                            query.clone()
                        )
                        .len(),
                        1
                    );
                    assert_eq!(
                        discharge(
                            &context,
                            Proposition::condition_is(observed.clone(), !truth)
                        )
                        .len(),
                        1
                    );
                    let missing = Proposition::condition_is(
                        crate::kernel::test_terms::conditions::int32_equal(
                            crate::kernel::test_terms::int32_variable(850_013),
                            crate::kernel::test_terms::int32_variable(850_014),
                        ),
                        true,
                    );
                    assert_eq!(
                        discharge(
                            &context,
                            Proposition::And(Box::new(query.clone()), Box::new(missing))
                        )
                        .len(),
                        1
                    );
                    assert!(
                        discharge(
                            &context,
                            Proposition::And(Box::new(query.clone()), Box::new(query))
                        )
                        .is_empty()
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    fn equalities(ty: MachineIntegerType) -> (StoredConditionTerm, StoredConditionTerm) {
        use crate::kernel::test_terms::{
            conditions, integer_observation, machine_literal, machine_variable,
        };
        let value = machine_variable(ty, Variable(912_801));
        let native =
            conditions::compare(ty, CompareRelation::Equal, &value, &machine_literal(ty, 0));
        let observed = crate::kernel::IntegerComparisonOperator::Equal.condition(
            integer_observation(ty, value).unwrap(),
            IntegerTerm::constant_i64(0),
        );
        (native, observed)
    }

    #[test]
    fn bounded_integer_guards_use_native_facts_in_both_truth_directions() {
        for ty in crate::kernel::machine_integer::FORMATS_32_64 {
            let _session = crate::kernel::VerificationSession::enter();
            let (native, observed) = equalities(ty);
            let empty = PureFactContext::new().defer_non_exact_condition_reasoning();
            let no_path_facts = ExecutionFacts::new();
            assert_eq!(
                decide_stored_with_facts(&empty, &no_path_facts, &observed),
                None
            );
            let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, right])) =
                crate::kernel::machine_integer::comparison::written_integer_comparison(
                    observed.producer_view(),
                )
            else {
                unreachable!()
            };
            let not_equal = crate::kernel::IntegerComparisonOperator::NotEqual
                .condition(left.as_ref().clone(), right.as_ref().clone());
            let other = crate::kernel::IntegerComparisonOperator::Equal.condition(
                crate::kernel::test_terms::integer_observation(
                    ty,
                    crate::kernel::test_terms::machine_variable(ty, Variable(912_802)),
                )
                .unwrap(),
                IntegerTerm::constant_i64(0),
            );
            for truth in [false, true] {
                let context = empty.clone().assume_condition_field(native.clone(), truth);
                assert_eq!(
                    decide_stored_with_facts(&context, &no_path_facts, &observed),
                    Some(truth)
                );
                assert_eq!(
                    decide_stored_with_facts(&context, &no_path_facts, &not_equal),
                    Some(!truth)
                );
                assert_eq!(
                    decide_stored_with_facts(&context, &no_path_facts, &other),
                    None
                );
                let path = ExecutionFacts::from(vec![ExecutionPureFact::new(
                    Proposition::condition_is(native.clone(), truth),
                )]);
                assert_eq!(
                    decide_stored_with_facts(&empty, &path, &observed),
                    Some(truth)
                );
                assert_eq!(
                    decide_stored_with_facts(&empty, &path, &not_equal),
                    Some(!truth)
                );
            }
        }
    }

    fn fresh_arithmetic_guards(ty: MachineIntegerType, require_unexported: bool) {
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, SharedMachineIntegerTerm,
        };
        for truth in [None, Some(false), Some(true)] {
            let _session = crate::kernel::VerificationSession::enter();
            let variable =
                |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
            let product = KernelTerm::machine_binary_shared(
                ty,
                MachineBinaryOp::Multiply,
                [variable(984001), variable(984002)],
            );
            let observed = |root| {
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap())
            };
            let a = observed(product.clone());
            let b = observed(variable(984003));
            let goal =
                crate::kernel::IntegerComparisonOperator::Equal.condition(a.clone(), b.clone());
            let opposite = crate::kernel::IntegerComparisonOperator::NotEqual.condition(a, b);
            let source = crate::kernel::test_terms::conditions::compare(
                ty,
                CompareRelation::Equal,
                &product,
                &variable(984003),
            );
            let exports = KernelTermExport::machine_export_count();
            let empty = PureFactContext::new().defer_non_exact_condition_reasoning();
            let context = truth.map_or_else(
                || empty.clone(),
                |truth| empty.clone().assume_condition_field(source.clone(), truth),
            );
            let no_path = ExecutionFacts::new();
            assert_eq!(
                decide_stored_with_facts(&context, &no_path, &goal),
                truth,
                "{ty:?}"
            );
            assert_eq!(
                decide_stored_with_facts(&context, &no_path, &opposite),
                truth.map(|x| !x)
            );
            if let Some(truth) = truth {
                let path = ExecutionFacts::from(vec![ExecutionPureFact::new(
                    Proposition::condition_is(source, truth),
                )]);
                assert_eq!(decide_stored_with_facts(&empty, &path, &goal), Some(truth));
                assert_eq!(
                    decide_stored_with_facts(&empty, &path, &opposite),
                    Some(!truth)
                );
            }
            if require_unexported {
                assert_eq!(KernelTermExport::machine_export_count(), exports, "{ty:?}");
            }
        }
    }

    #[test]
    fn fresh_word_guards_keep_operands_on_success_and_refusal() {
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            fresh_arithmetic_guards(ty, true);
        }
    }

    #[test]
    fn fresh_wide_guards_preserve_native_results() {
        // The general intrinsic wide-equality dispatcher remains a separate
        // migration boundary; this pins the execution adapter's verdicts.
        for ty in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            fresh_arithmetic_guards(ty, false);
        }
    }

    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/path_facts/native_observation_guard_tests.rs"
        );
    }
}

#[cfg(test)]
mod shared_reconstruction_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineIntegerType as T, MachineOperandView as V,
        SharedMachineIntegerTerm as S,
    };

    fn scaled(value: S, width: i64, wide: bool) -> AddressOffset {
        if wide {
            AddressOffset::int64_scaled(value, width, true)
        } else {
            AddressOffset::int32_scaled(value, width)
        }
    }

    #[test]
    fn shared_scaled_element_guards_preserve_signedness_and_stride() {
        for ty in [T::Int32, T::Int64, T::UInt64] {
            let _session = crate::kernel::VerificationSession::enter();
            let root = crate::kernel::test_terms::machine_variable(ty, Variable(1081101));
            let root = KernelTerm::machine_binary_shared(
                ty,
                crate::kernel::MachineBinaryOp::Add,
                [root.clone(), root],
            );
            let index = S::from_shared(ty, root).unwrap();
            let offset = if ty == T::Int32 {
                scaled(index.clone(), 8, false)
            } else {
                AddressOffset::int64_scaled(index.clone(), 8, ty == T::UInt64)
            };
            let exports = KernelTermExport::machine_export_count();
            let element = scaled_element_offset(&offset).unwrap();
            assert_eq!(element.signed, ty != T::UInt64);
            assert_eq!(element.stride, 8);
            let count = crate::kernel::test_terms::uint64_literal(10);
            let guards = wide_index_bound_conditions(
                &element.index,
                element.signed,
                V::Shared(&count),
                true,
                &PureFactContext::new(),
            );
            assert_eq!(guards.len(), if element.signed { 2 } else { 1 });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!index.has_boxed_operand());
        }
    }

    #[test]
    fn shared_offset_reconstruction_keeps_residues_and_width_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{int32_index, int32_literal, int32_sum, int32_var};
        let x = int32_var(Variable(1018201));
        let index = int32_index(int32_sum(x.clone(), int32_literal(1)));
        let offset = scaled(index.clone(), 4, false);
        let widened = crate::kernel::test_terms::legacy_cast(
            crate::kernel::MachineCastSpelling::UInt64From32,
            x,
        );
        let wide = scaled(V::Shared(&widened).retain(T::Int64), 4, true);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(shared_element_index_from_offset(&offset, 4), Some(index));
        assert!(shared_element_index_from_offset(&offset, 0).is_none());
        assert!(shared_element_index_from_offset(&offset, 8).is_none());
        let bytes = shared_byte_offset_from_pointer_offset(&offset).unwrap();
        assert!(matches!(
            bytes.operand_view().binary(),
            Some((T::Int32, MachineBinaryOp::Multiply, _))
        ));
        assert!(shared_byte_offset_from_pointer_offset(&wide).is_none());
        assert!(shared_element_index_from_offset(&wide, 4).is_none());
        let zero = scaled(
            V::Shared(&crate::kernel::test_terms::uint64_literal(u64::MAX)).retain(T::Int64),
            0,
            true,
        );
        assert_eq!(
            shared_byte_offset_from_pointer_offset(&zero)
                .unwrap()
                .operand_view()
                .word32_constant(),
            Some(0)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_wide_element_projection_requires_full_width_support() {
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::machine_binary_shared(
            T::UInt64,
            MachineBinaryOp::Add,
            [
                KernelTerm::variable(
                    KernelType::Program(T::UInt64.program_type()),
                    Variable(1018202),
                ),
                KernelTerm::variable(
                    KernelType::Program(T::UInt64.program_type()),
                    Variable(1018203),
                ),
            ],
        );
        let offset = scaled(V::Shared(&root).retain(T::Int64), 8, true);
        let limit = crate::kernel::test_terms::uint64_literal(i32::MAX as u64);
        let bound = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            T::UInt64,
            CompareRelation::LessEqual,
            [V::Shared(&root), V::Shared(&limit)],
        );
        let empty = PureFactContext::new();
        let bounded = empty.clone().assume_condition_field(bound.clone(), true);
        let low = root.checking_legacy_machine_conversion(T::UInt64, T::UInt32);
        let low_bound = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            T::UInt32,
            CompareRelation::LessEqual,
            [
                V::Shared(&low),
                V::Shared(&crate::kernel::test_terms::uint32_literal(i32::MAX as u32)),
            ],
        );
        let low_only = empty.clone().assume_condition_field(low_bound, true);
        let exports = KernelTermExport::machine_export_count();
        assert!(shared_element_index_from_offset_with_facts(&offset, 8, &bounded).is_some());
        for facts in [&empty, &low_only] {
            assert!(shared_element_index_from_offset_with_facts(&offset, 8, facts).is_none());
        }
        assert!(shared_element_index_from_offset_with_facts(&offset, 4, &bounded).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_rebuilt_element_sum_needs_nonoverflow_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{conditions, int32_index, int32_literal, int32_var};
        let x = int32_var(Variable(1018204));
        let y = int32_var(Variable(1018205));
        let offset = AddressOffset::raw_add(
            scaled(int32_index(x.clone()), 4, false),
            scaled(int32_index(y.clone()), 4, false),
        );
        let empty = PureFactContext::new();
        let mut bounded = empty.clone();
        for v in [x, y] {
            bounded = bounded
                .assume_condition_field(
                    conditions::signed_greater_equal(v.clone(), int32_literal(0)),
                    true,
                )
                .assume_condition_field(conditions::signed_less_equal(v, int32_literal(100)), true);
        }
        let exports = KernelTermExport::machine_export_count();
        assert!(!empty.element_index_rebuild_is_exact_for_width(&offset.clone(), 4));
        assert!(bounded.element_index_rebuild_is_exact_for_width(&offset.clone(), 4));
        let wraps = AddressOffset::raw_add(
            AddressOffset::constant(i64::from(i32::MAX) * 4),
            AddressOffset::constant(4),
        );
        assert!(!empty.element_index_rebuild_is_exact_for_width(&wraps.clone(), 4));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/reasoning/path_facts/shared_reconstruction_tests.rs");
    }
}

#[cfg(test)]
mod certified_merge_tests {
    use super::*;

    #[test]
    fn certified_outputs_do_not_become_path_guards() {
        let condition = |id| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::variable(Variable(id)),
                true,
            )
        };
        let branch = condition(991_010);
        let produced = condition(991_011);
        let required = condition(991_012);
        let goal = condition(991_013);
        let facts: ExecutionFacts = vec![
            ExecutionPureFact::new(branch.clone()),
            ExecutionPureFact::certified(produced.clone()),
        ]
        .into();
        let obligations = vec![ProofObligation::verification_condition(required.clone())];
        let (wrapped, introductions) =
            wrap_path_context_with_introductions(goal.clone(), &facts, &obligations);
        assert_eq!(
            wrapped,
            Proposition::Implies(
                Box::new(branch),
                Box::new(Proposition::Implies(Box::new(required), Box::new(goal)))
            )
        );
        assert_eq!(
            introductions,
            vec![
                LoweringIntroduction::PathFactGuard,
                LoweringIntroduction::ObligationGuard,
            ]
        );
        assert_eq!(facts[1].proposition(), &produced);
        assert!(
            assumptions_with_path_context(&PureFactContext::new(), &facts, &[])
                .proves_exact(&produced)
        );
    }

    #[test]
    fn certified_merge_keeps_already_known_facts_and_the_original_prefix() {
        let condition = crate::kernel::test_terms::conditions::int32_equal(
            crate::kernel::test_terms::int32_variable(1024000),
            crate::kernel::test_terms::int32_literal(7),
        );
        let proposition = Proposition::condition_is(condition.clone(), true);
        let context = PureFactContext::new().assume_condition_field(condition, true);
        let prefix: ExecutionFacts = vec![ExecutionPureFact::new(proposition.clone())].into();
        let produced: ExecutionFacts = vec![ExecutionPureFact::certified(proposition)].into();
        let (merged, changed) = merge_facts_with_changes(&prefix, &produced, &context).unwrap();
        assert_eq!(changed, vec![1]);
        assert_eq!(merged.len(), 2);
        assert!(!prefix[0].is_certified());
        assert!(!merged[0].is_certified());
        assert!(merged[1].is_certified());
        assert!(std::sync::Arc::ptr_eq(
            merged.plain_fact_at(0).unwrap(),
            prefix.plain_fact_at(0).unwrap(),
        ));
        assert!(std::sync::Arc::ptr_eq(
            merged.plain_fact_at(1).unwrap(),
            produced.plain_fact_at(0).unwrap(),
        ));
        let retained = assumptions_with_path_context(&context, &merged, &[]);
        assert!(retained.proves_exact(merged[1].proposition()));
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/reasoning/path_facts/certified_merge_tests.rs");
    }
}

#[cfg(test)]
mod integer_distinctness_tests {
    use crate::kernel::*;

    fn sum(left: u64, right: u64) -> IntegerTerm {
        IntegerTerm::add(
            IntegerTerm::Variable(Variable(left)),
            IntegerTerm::Variable(Variable(right)),
        )
    }

    #[test]
    fn commuted_integer_sums_are_not_disproved_equal() {
        let claim = Proposition::Equal(
            Term::Integer(sum(1, 2).into()),
            Term::Integer(sum(2, 1).into()),
        );
        assert!(!super::disprove_builtin_prop(&claim));
        assert!(!super::solve_builtin_prop(&Proposition::Not(Box::new(
            claim
        ))));
    }

    #[test]
    fn different_integer_literals_are_disproved_equal() {
        let claim = Proposition::Equal(
            Term::Integer(IntegerTerm::Constant(1.into()).into()),
            Term::Integer(IntegerTerm::Constant(2.into()).into()),
        );
        assert!(super::disprove_builtin_prop(&claim));
    }
}
