//! The `Bool` sort's logic rules in the fact context and the e-graph
//! (`design/machine-integers.md`, Stage 5; `kernel/primitives/bool_sort.rs`):
//! L-If opened on demand, L-Eq merging two values' classes, L-Unfold's
//! defining equation, and the traversals the sort's value forms take part in.

use super::*;
use crate::kernel::VerificationSession;

pub(super) fn binder(id: u64) -> StoredConditionTerm {
    crate::kernel::StoredConditionTerm::variable(Variable(id))
}

pub(super) fn word(id: u64) -> OldMachineTerm {
    OldMachineTerm::Variable(Variable(id))
}

/// `x > 0` over the `int32` word `x`.
pub(super) fn positive(id: u64) -> StoredConditionTerm {
    OldConditionTerm::signed_greater_than(word(id), OldMachineTerm::constant(0))
}

/// The application `name(x)` of a `-> Bool` function to the `int32` word `x`.
pub(super) fn applied(name: &str, id: u64) -> StoredConditionTerm {
    let call = crate::kernel::SharedPureApplication::intern(
        name.into(),
        vec![PureFunctionArgument::Value(ProgramValue::Int32(word(id)))],
    );
    StoredConditionTerm::from_written_call(&call)
}

fn unfolding_equation(name: &str, id: u64, body: impl Into<StoredConditionTerm>) -> Proposition {
    use crate::kernel::{KernelTerm, KernelType};
    let argument = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id));
    let call = KernelTerm::checked_call(KernelType::Bool, name.into(), vec![argument]);
    let equality = KernelTerm::boolean_equal_raw([call, body.into().kernel_operand()]);
    Proposition::condition_is(StoredConditionTerm::from_root(equality).unwrap(), true)
}

pub(super) fn bool_if(
    condition: impl Into<StoredConditionTerm>,
    then_condition: impl Into<StoredConditionTerm>,
    else_condition: impl Into<StoredConditionTerm>,
) -> StoredConditionTerm {
    crate::kernel::StoredConditionTerm::boolean_if_raw(condition, then_condition, else_condition)
}

pub(super) fn bool_equal(
    left: impl Into<StoredConditionTerm>,
    right: impl Into<StoredConditionTerm>,
) -> StoredConditionTerm {
    StoredConditionTerm::boolean_equal_raw(left, right)
}

#[test]
fn the_constructors_fold_only_what_their_shape_decides() {
    let _session = VerificationSession::enter();
    let (c, a, b) = (positive(1), binder(2), binder(3));
    let [c, a, b] = [c.into(), a, b].map(|value| value.kernel_operand());
    assert_eq!(
        KernelTerm::boolean_if([KernelTerm::boolean_literal(true), a.clone(), b.clone()]),
        a
    );
    assert_eq!(
        KernelTerm::boolean_if([KernelTerm::boolean_literal(false), a.clone(), b.clone()]),
        b
    );
    assert_eq!(KernelTerm::boolean_if([c.clone(), a.clone(), a.clone()]), a);
    assert_eq!(
        KernelTerm::boolean_if([c.clone(), a.clone(), b.clone()]),
        KernelTerm::boolean_if_raw([c, a.clone(), b.clone()])
    );
    assert_eq!(
        KernelTerm::boolean_equal([a.clone(), a.clone()]),
        KernelTerm::boolean_literal(true)
    );
    assert_eq!(
        KernelTerm::boolean_equal([a.clone(), b.clone()]),
        KernelTerm::boolean_equal_raw([a, b])
    );
}

#[test]
fn opening_a_conditional_is_its_case_split() {
    let _session = VerificationSession::enter();
    let (c, a, b) = (positive(10), binder(11), binder(12));
    let split = bool_if(c.clone(), a.clone(), b.clone()).open_bool_if(false);
    assert_eq!(
        split,
        Some(Proposition::Or(
            Box::new(Proposition::And(
                Box::new(Proposition::condition_is(c.clone(), true)),
                Box::new(Proposition::condition_is(a.clone(), false)),
            )),
            Box::new(Proposition::And(
                Box::new(Proposition::condition_is(c, false)),
                Box::new(Proposition::condition_is(b, false)),
            )),
        ))
    );
    assert_eq!(binder(13).open_bool_if(true), None);
}

/// Rule L-If, decided on demand: a known condition selects its branch,
/// branches known alike decide the conditional without its condition, and
/// a conditional nothing decides stays open. Assuming a conditional files
/// it as one fact and decides nothing else.
#[test]
fn a_conditional_is_decided_by_its_condition_or_by_branches_that_agree() {
    let _session = VerificationSession::enter();
    let (c, a, b) = (positive(20), binder(21), binder(22));
    let conditional = bool_if(c.clone(), a.clone(), b.clone());
    let context = PureFactContext::new();
    assert_eq!(
        context.decide_boolean_operand(conditional.operand_view()),
        None
    );

    let selected = context
        .clone()
        .assume_condition_field(c.clone(), true)
        .assume_proposition(Proposition::condition_is(a.clone(), true));
    assert_eq!(
        selected.decide_boolean_operand(conditional.operand_view()),
        Some(true)
    );
    let other = context
        .clone()
        .assume_condition_field(c.clone(), false)
        .assume_proposition(Proposition::condition_is(b.clone(), false));
    assert_eq!(
        other.decide_boolean_operand(conditional.operand_view()),
        Some(false)
    );

    let agreeing = context
        .clone()
        .assume_proposition(Proposition::condition_is(a.clone(), true))
        .assume_proposition(Proposition::condition_is(b.clone(), true));
    assert_eq!(
        agreeing.decide_boolean_operand(conditional.operand_view()),
        Some(true)
    );
    let disagreeing = context
        .clone()
        .assume_proposition(Proposition::condition_is(a.clone(), true))
        .assume_proposition(Proposition::condition_is(b.clone(), false));
    assert_eq!(
        disagreeing.decide_boolean_operand(conditional.operand_view()),
        None
    );

    let assumed = context.assume_proposition(Proposition::condition_is(conditional.clone(), true));
    assert_eq!(
        assumed.decide_boolean_operand(conditional.operand_view()),
        Some(true)
    );
    assert_eq!(assumed.decide_boolean_operand(c.producer_view()), None);
    assert_eq!(assumed.decide_boolean_operand(a.operand_view()), None);
}

/// Rule L-Eq: a true equality makes two values one class, which carries
/// either one's truth to the other, whichever was filed first.
#[test]
fn a_true_equality_carries_truth_between_its_operands_in_either_order() {
    let _session = VerificationSession::enter();
    let (application, flag) = (applied("valid", 30), binder(31));
    let equality = StoredConditionTerm::boolean_equal_raw(application.clone(), flag.clone());
    let fact_first = PureFactContext::new()
        .assume_proposition(Proposition::condition_is(flag.clone(), true))
        .assume_stored_condition(equality.clone(), true, None);
    assert_eq!(
        fact_first.decide_boolean_operand(application.operand_view()),
        Some(true)
    );
    let equality_first = PureFactContext::new()
        .assume_stored_condition(equality.clone(), true, None)
        .assume_proposition(Proposition::condition_is(flag.clone(), false));
    assert_eq!(
        equality_first.decide_boolean_operand(application.operand_view()),
        Some(false)
    );
    let from_application = PureFactContext::new()
        .assume_stored_condition(equality, true, None)
        .assume_stored_condition(application, true, None);
    assert_eq!(
        from_application.decide_boolean_operand(flag.operand_view()),
        Some(true)
    );
}

#[test]
fn restricted_context_preserves_the_selected_literal_and_its_stated_polarity() {
    let _session = VerificationSession::enter();
    for literal in [false, true] {
        let selected = StoredConditionTerm::constant(literal);
        let omitted = StoredConditionTerm::constant(!literal);
        let parent = PureFactContext::new().assume_condition_field(omitted.clone(), !literal);
        for stated in [false, true] {
            let restricted = parent.restricted_to_stored_facts(&[(selected.clone(), stated)], &[]);
            assert_eq!(
                restricted.exact_written_condition_value(&selected),
                Some(stated)
            );
            assert_eq!(restricted.exact_written_condition_value(&omitted), None);
        }
    }
}

#[test]
fn equation_partner_index_borrows_both_operands_from_the_admitted_fact() {
    let _session = VerificationSession::enter();
    let equation = bool_equal(positive(32), binder(33));
    let [left, right] = equation.producer_view().equality().unwrap();
    for polarity in [false, true] {
        let mut context = PureFactContext::new()
            .assume_proposition(Proposition::condition_is(equation.clone(), polarity));
        let check = |context: &PureFactContext| {
            for (query, other) in [(left, right), (right, left)] {
                let partners = context
                    .bool_equation_partners
                    .get_by(|operand| query.cmp_written(operand.view()))
                    .unwrap();
                let (partner, value) = partners.iter().next().unwrap();
                let (BooleanOperandView::Shared(actual), BooleanOperandView::Shared(expected)) =
                    (partner.view(), other)
                else {
                    panic!("retained equation operand")
                };
                assert_eq!(actual, expected);
                assert_eq!(*value, polarity);
            }
        };
        check(&context);
        context.rebuild_condition_match_indexes();
        check(&context);
    }
}

#[test]
fn cold_equation_partner_lookup_keeps_call_roots() {
    use crate::kernel::{BooleanOperandView, KernelTerm, KernelType};
    let _session = VerificationSession::enter();
    let argument = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(39));
    let call = KernelTerm::checked_call(KernelType::Bool, "indexed".into(), vec![argument]);
    let literal = KernelTerm::boolean_literal(true);
    let written_call = applied("indexed", 39);
    for polarity in [true, false] {
        let equation = KernelTerm::boolean_equal_raw([call.clone(), literal.clone()]);
        let stored = StoredConditionTerm::from_root(equation.clone()).unwrap();
        let source = Proposition::condition_is(stored, polarity);
        let mut context = PureFactContext::new().assume_proposition(source);
        context.rebuild_condition_match_indexes();
        let partners = context
            .bool_equation_partners
            .get_by(|operand| {
                crate::kernel::StoredConditionTerm::constant(true)
                    .producer_view()
                    .cmp_written(operand.view())
            })
            .unwrap();
        assert!(
            matches!(partners.iter().next().unwrap().0.view(), BooleanOperandView::Shared(root) if root == &call)
        );
        assert_eq!(
            context.decide_boolean_operand(written_call.operand_view()),
            Some(polarity)
        );
        assert!(equation.cached_condition_output().is_none());
        assert!(call.cached_condition_output().is_none());
    }
}

#[test]
fn selected_implication_retains_its_boolean_call_conclusion() {
    let _session = VerificationSession::enter();
    let call = applied("selected_conclusion", 597);
    let other = applied("other_conclusion", 597);
    let premise = Proposition::condition_is(binder(598), true);
    for value in [false, true] {
        let conclusion = Proposition::condition_is(call.clone(), value);
        let implication =
            Proposition::Implies(Box::new(premise.clone()), Box::new(conclusion.clone()));
        let context = PureFactContext::new().assume_proposition(implication.clone());
        assert!(!context.proposition_proves_condition(&implication, call.producer_view(), value));
        let context = context.assume_proposition(premise.clone());
        assert!(context.proposition_proves_condition(&implication, call.producer_view(), value));
        assert!(!context.proposition_proves_condition(&implication, call.producer_view(), !value));
        assert!(!context.proposition_proves_condition(&implication, other.producer_view(), value));
        assert!(call.root().unwrap().cached_condition_output().is_none());
    }
}

#[test]
fn float_load_index_keeps_the_written_fact_and_skips_boolean_call_arguments() {
    use crate::kernel::{
        FloatClassification, KernelTerm, KernelTermImport, KernelType, ProgramPoint,
    };
    let _session = VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let visible = Address::symbolic(Variable(591));
    let hidden = Address::symbolic(Variable(592));
    let read = |address: &Address| {
        OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            address.clone(),
            LoadKind::Float32,
        )
    };
    let mut import = KernelTermImport::default();
    let argument = import.boolean_call_operand(PureFunctionArgument::Value(ProgramValue::Float32(
        read(&hidden),
    )));
    let call = KernelTerm::checked_call(KernelType::Bool, "contains_read".into(), vec![argument]);
    let comparison =
        OldConditionTerm::float32_classification(read(&visible), FloatClassification::Finite)
            .kernel_operand();
    let equality = KernelTerm::boolean_equal_raw([call.clone(), comparison]);
    let stored = StoredConditionTerm::from_root(equality.clone()).unwrap();
    let mut context = PureFactContext::new();
    context.condition_facts = context.condition_facts.with_inserted(stored.clone(), false);
    context.adjust_memory_load_condition_index(&stored);
    let mut candidates = context.exact_memory_load_condition_candidates(&visible);
    let (source, value) = candidates.next().unwrap();
    assert!(!value);
    assert_eq!(source.root(), Some(&equality));
    assert!(candidates.next().is_none());
    assert!(
        context
            .exact_memory_load_condition_candidates(&hidden)
            .next()
            .is_none()
    );
    assert!(equality.cached_condition_output().is_none());
    assert!(call.cached_condition_output().is_none());
}

#[test]
fn admission_indexes_keep_boolean_calls_exact_inside_compound_comparison_keys() {
    use super::observation_comparisons::PropositionKey;
    use crate::kernel::{KernelTerm, KernelType};
    let _session = VerificationSession::enter();
    let call = KernelTerm::checked_call(KernelType::Bool, "exact_call".into(), vec![]);
    let stored = StoredConditionTerm::from_root(call.clone()).unwrap();
    let fact = Proposition::condition_is(stored, true);
    let mut context = PureFactContext::new();
    context.adjust_pointer_class_fact(&fact);
    context.adjust_comparison_view(&fact);
    let compound = Proposition::And(
        Box::new(fact.clone()),
        Box::new(Proposition::condition_is(positive(594), true)),
    );
    let Some(PropositionKey::And(left, right)) = PropositionKey::for_source(&compound) else {
        panic!("compound has a machine comparison")
    };
    assert!(matches!(*left, PropositionKey::Exact(source) if source == fact));
    assert!(matches!(*right, PropositionKey::Comparison(_)));
    assert!(call.cached_condition_output().is_none());
}

#[test]
fn first_call_admission_keeps_its_root_and_matches_native_graph_truth() {
    use crate::kernel::{KernelTerm, KernelType};
    let _session = VerificationSession::enter();
    for truth in [false, true] {
        let name = if truth { "admit_yes" } else { "admit_no" };
        let arg = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(597));
        let call = KernelTerm::checked_call(KernelType::Bool, name.into(), vec![arg]);
        let condition = StoredConditionTerm::from_root(call.clone()).unwrap();
        let source = Proposition::condition_is(condition.clone(), truth);
        let mut context = PureFactContext::new().assume_proposition(source.clone());
        assert!(
            call.cached_condition_output().is_none(),
            "first call admission"
        );
        let fingerprint = context.content_fingerprint;
        context.recompute_content_fingerprint();
        context.rebuild_condition_match_indexes();
        assert_eq!(context.content_fingerprint, fingerprint);
        assert!(call.cached_condition_output().is_none());
        let native = applied(name, 597);
        assert!(
            context
                .equality_graph
                .knows_bool_value(native.producer_view(), truth)
        );
        assert!(
            !context
                .equality_graph
                .knows_bool_value(native.producer_view(), !truth)
        );
        assert_eq!(
            context.condition_facts.stored_premise(&condition, truth),
            Some(source)
        );
        let reference = PureFactContext::new().assume_stored_condition(native, truth, None);
        assert_eq!(context.content_fingerprint, reference.content_fingerprint);
        let conflict = context.assume_proposition(Proposition::condition_is(condition, !truth));
        assert!(conflict.is_inconsistent());
    }
}

/// A chain of true equalities is one class, and a false equality between
/// two of its members contradicts it.
#[test]
fn a_false_equality_contradicts_a_merge_of_its_operands() {
    let _session = VerificationSession::enter();
    let (a, b, c) = (binder(40), applied("p", 41), applied("q", 42));
    let context = PureFactContext::new()
        .assume_stored_condition(
            StoredConditionTerm::boolean_equal_raw(a.clone(), b.clone()),
            true,
            None,
        )
        .assume_stored_condition(
            StoredConditionTerm::boolean_equal_raw(b.clone(), c.clone()),
            true,
            None,
        );
    assert_eq!(
        context.decide_boolean_operand(
            StoredConditionTerm::boolean_equal_raw(a.clone(), c.clone()).operand_view()
        ),
        Some(true)
    );
    assert!(!context.is_inconsistent());
    let contradicted =
        context.assume_stored_condition(StoredConditionTerm::boolean_equal_raw(a, c), false, None);
    assert!(contradicted.is_inconsistent());
}

/// Applications of one function to equal arguments are one value.
#[test]
fn applications_to_equal_arguments_are_congruent() {
    let _session = VerificationSession::enter();
    let (left, right) = (applied("valid", 50), applied("valid", 51));
    let context = PureFactContext::new();
    assert_eq!(
        context.decide_boolean_operand(
            StoredConditionTerm::boolean_equal_raw(left.clone(), right.clone()).operand_view()
        ),
        None
    );
    let equal_arguments =
        context.assume_condition_field(OldConditionTerm::equal(word(50), word(51)), true);
    assert_eq!(
        equal_arguments.decide_boolean_operand(
            StoredConditionTerm::boolean_equal_raw(left.clone(), right.clone()).operand_view()
        ),
        Some(true)
    );
    let known = equal_arguments.assume_stored_condition(left, false, None);
    assert_eq!(
        known.decide_boolean_operand(right.operand_view()),
        Some(false)
    );
    assert_eq!(
        known.decide_boolean_operand(applied("other", 51).operand_view()),
        None
    );
}

/// Rule L-Unfold: the defining equation of `positive(x)`, whose body is
/// `x > 0`, decides the application wherever the body is decided.
#[test]
fn an_unfolded_application_has_its_body_s_truth() {
    let _session = VerificationSession::enter();
    let equation = unfolding_equation("positive", 60, positive(60));
    let context = PureFactContext::new().assume_proposition(equation);
    let applied_value = applied("positive", 60);
    assert_eq!(
        context.decide_boolean_operand(applied_value.operand_view()),
        None
    );
    assert_eq!(
        context
            .clone()
            .assume_condition_field(positive(60), true)
            .decide_boolean_operand(applied_value.operand_view()),
        Some(true)
    );
    assert_eq!(
        context
            .assume_condition_field(positive(60), false)
            .decide_boolean_operand(applied_value.operand_view()),
        Some(false)
    );
}

/// A read of a `bool` cell is one value per state and pointer, so its
/// equality with a binder carries the binder's truth.
#[test]
fn a_bool_read_is_one_value_per_cell() {
    let _session = VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let read = || {
        crate::kernel::StoredConditionTerm::boolean_cell_read(
            crate::kernel::ProgramPoint::at(&memory),
            Address::symbolic(Variable(70)),
        )
    };
    let context = PureFactContext::new()
        .assume_proposition(Proposition::condition_is(
            bool_equal(read(), binder(71)),
            true,
        ))
        .assume_proposition(Proposition::condition_is(binder(71), true));
    assert_eq!(
        context.decide_boolean_operand(read().operand_view()),
        Some(true)
    );
}

/// Substituting a word variable reaches a `Bool` value's comparisons,
/// arguments and read addresses.
#[test]
fn substitution_reaches_every_part_of_a_bool_value() {
    let _session = VerificationSession::enter();
    let value = |id| {
        crate::kernel::KernelTerm::boolean_if_raw([
            StoredConditionTerm::from(positive(id)).kernel_operand(),
            applied("valid", id).kernel_operand(),
            StoredConditionTerm::boolean_equal_raw(binder(81), positive(id)).kernel_operand(),
        ])
    };
    let rewritten = crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
        &value(80),
        Variable(80),
        &word(82),
    )
    .unwrap();
    let stored = StoredConditionTerm::from_root(rewritten).unwrap();
    assert_eq!(stored, StoredConditionTerm::from_root(value(82)).unwrap());
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_stored_condition_index_variables(&stored, &mut variables);
    assert!(variables.contains(&Variable(82)));
    assert!(!variables.contains(&Variable(80)));
}

/// `b as int32` (rule C1, Stage 5).
pub(super) fn cast(condition: impl Into<StoredConditionTerm>) -> OldMachineTerm {
    OldMachineTerm::bool_cast_stored(MachineIntegerType::Int32, condition.into())
}

fn word_equal(left: OldMachineTerm, right: OldMachineTerm) -> StoredConditionTerm {
    OldConditionTerm::equal(left, right)
}

/// Rule C1 links a cast with its `Bool` both ways: the constant the cast's
/// class holds decides the `Bool`, a cast unequal to 0 is 1, a decided
/// `Bool`'s cast is its constant, and any other constant is a
/// contradiction.
#[test]
fn rule_c1_links_a_cast_with_its_bool_in_both_directions() {
    let _session = VerificationSession::enter();
    let (b, x) = (applied("member", 60), word(61));
    let with = |value: u32, truth: bool| {
        PureFactContext::new()
            .assume_condition_field(word_equal(x.clone(), cast(b.clone())), true)
            .assume_condition_field(
                word_equal(x.clone(), OldMachineTerm::constant(value)),
                truth,
            )
    };
    assert_eq!(
        with(0, true).decide_boolean_operand(b.operand_view()),
        Some(false)
    );
    assert_eq!(
        with(1, true).decide_boolean_operand(b.operand_view()),
        Some(true)
    );
    assert_eq!(
        with(0, false).decide_boolean_operand(b.operand_view()),
        Some(true)
    );
    assert_eq!(
        with(1, false).decide_boolean_operand(b.operand_view()),
        Some(false)
    );
    let decided = PureFactContext::new().assume_stored_condition(b.clone(), true, None);
    assert_eq!(
        decided.decide_boolean_operand(
            word_equal(cast(b.clone()), OldMachineTerm::constant(1)).producer_view()
        ),
        Some(true)
    );
    let two = PureFactContext::new()
        .assume_condition_field(word_equal(cast(b), OldMachineTerm::constant(2)), true);
    assert!(two.is_inconsistent());
}

/// Two casts in one class have `Bool`s of one truth (rule C1).
#[test]
fn two_casts_in_one_class_have_equal_bools() {
    let _session = VerificationSession::enter();
    let (a, b) = (binder(70), applied("p", 71));
    let context = PureFactContext::new()
        .assume_condition_field(word_equal(cast(a.clone()), cast(b.clone())), true)
        .assume_proposition(Proposition::condition_is(a, true));
    assert_eq!(context.decide_boolean_operand(b.operand_view()), Some(true));
}

/// A `Bool` equality fact, true or false, decides one operand from the
/// other (rule L-Eq), through the operand index and no other fact.
#[test]
fn a_bool_equality_fact_decides_one_operand_from_the_other() {
    let _session = VerificationSession::enter();
    let (a, b) = (binder(80), binder(81));
    let unequal = PureFactContext::new()
        .assume_proposition(Proposition::condition_is(
            bool_equal(a.clone(), b.clone()),
            false,
        ))
        .assume_proposition(Proposition::condition_is(a.clone(), true));
    assert_eq!(
        unequal.decide_boolean_operand(b.operand_view()),
        Some(false)
    );
    let equal = PureFactContext::new()
        .assume_proposition(Proposition::condition_is(
            bool_equal(a.clone(), b.clone()),
            true,
        ))
        .assume_proposition(Proposition::condition_is(b, false));
    assert_eq!(equal.decide_boolean_operand(a.operand_view()), Some(false));
}

/// A `Bool` binder instantiated with a value's word takes that value's
/// truth: a cast's operand, or C's test of any other word.
#[test]
fn a_bool_binder_takes_the_truth_of_its_instance() {
    let _session = VerificationSession::enter();
    let flag = Variable(90);
    let value = OldMachineTerm::bool_cast_stored(
        MachineIntegerType::UInt8,
        crate::kernel::StoredConditionTerm::variable(flag),
    );
    let instance = applied("q", 91);
    let substituted = crate::kernel::reasoning::substitute_bitvector_variable(
        &value,
        flag,
        &OldMachineTerm::bool_cast_stored(MachineIntegerType::UInt8, instance.clone()),
    );
    assert_eq!(substituted.bool_cast_operand(), Some(&instance));
}
#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/bool_sort_tests.rs");
}
