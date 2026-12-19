//! The same typed input must be visible to graph registration, explicit
//! replacement and closing/opening, independent of the result and siblings.
use super::{PureFactStore, propositions_are_alpha_equal};
use crate::kernel::*;

fn equation(a: KernelTerm, b: KernelTerm) -> Proposition {
    let condition = match a.ty() {
        KernelType::Integer => StoredConditionTerm::from_root(
            KernelTerm::integer_comparison(IntegerComparisonOperator::Equal, [a, b]).unwrap(),
        )
        .unwrap(),
        KernelType::Bool => {
            StoredConditionTerm::from_root(KernelTerm::boolean_equal_raw([a, b])).unwrap()
        }
        _ => {
            let [l, r] = [a, b].map(|t| StoredMachineTerm::from_root(t).unwrap());
            l.compare(CompareRelation::Equal, &r).unwrap()
        }
    };
    Proposition::condition_is(condition, true)
}

fn cases(mut check: impl FnMut(&dyn Fn(Variable) -> Proposition, &Proposition, Sort)) {
    let types = [
        KernelType::Program(ProgramType::Int32),
        KernelType::Integer,
        KernelType::Bool,
    ];
    let pointer = |id| {
        KernelTerm::shared_pointer_value(
            Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32Pointer)
                .shared()
                .clone(),
        )
    };
    let guard = KernelTerm::variable(KernelType::Bool, Variable(1007));
    let literal = KernelTerm::int32_literal;
    let siblings = [
        None,
        Some(literal(44)),
        Some(KernelTerm::written_conditional([guard.clone(), literal(44), literal(45)]).unwrap()),
        Some(pointer(21)),
        Some(KernelTerm::written_conditional([guard, pointer(21), pointer(22)]).unwrap()),
    ];
    let mut total = 0;
    for src in &types {
        let sort = match src {
            KernelType::Bool => Sort::Condition,
            KernelType::Integer => Sort::Integer,
            _ => Sort::INT32,
        };
        let input = |v| KernelTerm::variable(src.clone(), v);
        let premise = equation(input(Variable(10)), input(Variable(11)));
        for dst in &types {
            for (index, sibling) in siblings.iter().enumerate() {
                for pos in 0..=usize::from(sibling.is_some()) {
                    let args = |v| {
                        let mut args = vec![input(v)];
                        if let Some(sibling) = sibling {
                            args.insert(pos, sibling.clone());
                        }
                        args
                    };
                    let parameters = args(Variable(10)).iter().map(|a| a.ty().clone()).collect();
                    let signature = PureFunctionSignature::new(
                        format!("observe_{index}_{pos}"),
                        parameters,
                        dst.clone(),
                    )
                    .unwrap();
                    let claim = |v| {
                        let call = KernelTerm::call(&signature, args(v)).unwrap();
                        match dst {
                            KernelType::Bool => Proposition::condition_is(
                                StoredConditionTerm::from_root(call).unwrap(),
                                true,
                            ),
                            KernelType::Integer => {
                                equation(call, KernelTerm::integer_literal(17.into()))
                            }
                            _ => equation(call, literal(17)),
                        }
                    };
                    total += 1;
                    check(&claim, &premise, sort.clone());
                }
            }
        }
    }
    assert_eq!(total, 81);
}

#[test]
fn mixed_calls_respect_equality_in_both_orders() {
    let _session = VerificationSession::enter();
    cases(|claim, premise, _| {
        let (a, b) = (claim(Variable(10)), claim(Variable(11)));
        let original = PureFactContext::new().assume_proposition(a.clone());
        assert!(!original.contains_known(&b));
        assert!(
            original
                .assume_proposition(premise.clone())
                .contains_known(&b)
        );
        let early = PureFactContext::new().assume_proposition(premise.clone());
        assert!(!early.contains_known(&b));
        assert!(early.assume_proposition(a).contains_known(&b));
    });
}

#[test]
fn mixed_calls_rewrite_the_selected_slot() {
    let _session = VerificationSession::enter();
    cases(|claim, premise, _| {
        let goal = claim(Variable(10));
        assert!(
            PureFactStore::from_ordered(&[])
                .check_equality_rewrite(&goal, premise)
                .is_err()
        );
        let store = PureFactStore::from_ordered(std::slice::from_ref(premise));
        let rewritten = store.check_equality_rewrite(&goal, premise).unwrap();
        assert_eq!(rewritten.proposition(), &claim(Variable(11)));
    });
}

#[test]
fn boolean_rewrite_requires_an_occurrence_after_literal_guard_selection() {
    let _session = VerificationSession::enter();
    let var = |n| KernelTerm::variable(KernelType::Bool, Variable(n));
    let lit = KernelTerm::boolean_literal;
    let choice = |no| KernelTerm::boolean_if_raw([var(1), lit(true), no]);
    let inner = |guard| KernelTerm::boolean_if_raw([guard, var(2), var(3)]);
    let cast = |b| KernelTerm::bool_cast(MachineIntegerType::Int32, b).unwrap();
    let goal = |value| equation(cast(var(4)), cast(value));
    let check = |source: KernelTerm, target: KernelTerm, input: KernelTerm| {
        let premise = equation(source, target);
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
        facts.check_equality_rewrite(&goal(input), &premise)
    };
    for value in [false, true] {
        let branch = inner(KernelTerm::boolean_equal_raw([lit(value), lit(true)]));
        let source = choice(branch.clone());
        let input = choice(if value { var(2) } else { var(3) });
        let expected = goal(branch.clone());
        assert_eq!(
            check(source.clone(), branch.clone(), input.clone())
                .unwrap()
                .proposition(),
            &expected
        );
        assert!(check(source.clone(), branch.clone(), choice(var(5))).is_err());
        let unknown = choice(inner(KernelTerm::boolean_equal_raw([var(6), lit(true)])));
        assert!(check(unknown, branch.clone(), input.clone()).is_err());
        let premise = equation(source.clone(), branch.clone());
        assert!(
            PureFactStore::from_ordered(&[])
                .check_equality_rewrite(&goal(input.clone()), &premise)
                .is_err()
        );
        // The written occurrence takes precedence over a selected one.
        let both = equation(cast(source), cast(input.clone()));
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
        assert_eq!(
            facts
                .check_equality_rewrite(&both, &premise)
                .unwrap()
                .proposition(),
            &equation(cast(branch), cast(input))
        );
    }
}

#[test]
fn mixed_calls_open_the_selected_slot() {
    let _session = VerificationSession::enter();
    cases(|claim, _, sort| {
        let a = claim(Variable(10));
        let q = quantifiers::close_forall(BinderName::default(), Variable(10), sort.clone(), &a)
            .unwrap();
        let Proposition::ForAll { var, body, .. } = q else {
            unreachable!()
        };
        assert_eq!(*body, claim(*var));
        let (v, opened) = quantifiers::open_quantifier(var, &sort, &body).unwrap();
        assert_eq!(opened, claim(v));
        assert_ne!(opened, a);
    });
}

#[test]
fn mixed_calls_distinguish_free_and_bound_occurrences() {
    let _session = VerificationSession::enter();
    cases(|claim, _, sort| {
        let close = |id, arg| {
            quantifiers::close_forall(
                BinderName::default(),
                Variable(id),
                sort.clone(),
                &claim(Variable(arg)),
            )
            .unwrap()
        };
        let quantified = close(10, 10);
        let key = |p: &Proposition| {
            super::fact_keys::proposition_identity_key(p).expect("typed application alpha key")
        };
        assert_eq!(key(&quantified), key(&close(11, 11)));
        assert_ne!(key(&quantified), key(&close(11, 10)));
        assert!(propositions_are_alpha_equal(&quantified, &close(11, 11)));
        assert!(!propositions_are_alpha_equal(&quantified, &close(11, 10)));
    });
}

fn predicate(arguments: Vec<KernelTerm>) -> Proposition {
    let types = arguments.iter().map(|t| t.ty().clone()).collect();
    let signature = PureFunctionSignature::new("observe".into(), types, KernelType::Bool).unwrap();
    let call = KernelTerm::call(&signature, arguments).unwrap();
    Proposition::condition_is(StoredConditionTerm::from_root(call).unwrap(), true)
}

#[test]
fn a_mixed_prefix_renames_each_carrier_simultaneously() {
    let _session = VerificationSession::enter();
    let name = Variable(880);
    let flag = Variable(881);
    let data = AlgebraicType::parameter("Item".into());
    let args = |program, integer, algebraic, condition| {
        predicate(vec![
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), program),
            KernelTerm::variable(KernelType::Integer, integer),
            KernelTerm::variable(KernelType::Algebraic(data.clone()), algebraic),
            KernelTerm::variable(KernelType::Bool, condition),
        ])
    };
    let body = args(name, name, name, flag);
    let binders = [
        (BinderName::default(), name, Sort::INT32),
        (BinderName::default(), name, Sort::Integer),
        (BinderName::default(), name, Sort::Algebraic(data.clone())),
        (BinderName::default(), flag, Sort::Condition),
    ];
    let batch = quantifiers::close_foralls(&binders, &body).unwrap();
    let separate = binders.iter().rev().fold(body, |p, (binder, v, sort)| {
        quantifiers::close_forall(binder.clone(), *v, sort.clone(), &p).unwrap()
    });
    assert_eq!(batch, separate);
    let mut closed = &batch;
    for (_, _, sort) in &binders {
        let Proposition::ForAll {
            sort: actual, body, ..
        } = closed
        else {
            unreachable!()
        };
        assert_eq!(actual, sort);
        closed = body;
    }
    assert_eq!(
        *closed,
        args(
            Variable::bound(3),
            Variable::bound(2),
            Variable::bound(1),
            Variable::bound(0)
        )
    );
}

#[test]
fn two_equal_slot_identities_do_not_turn_a_swap_into_a_chain() {
    use super::term_rewrite::{
        TermRewrite, TypedProgramValueReplacement as Change, without_match_reduction,
    };
    use std::collections::BTreeMap;
    let _session = VerificationSession::enter();
    let (x, y) = (Variable(45), Variable(46));
    let word = |v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), v);
    let integer = |v| KernelTerm::variable(KernelType::Integer, v);
    let claim = |v, w| predicate(vec![word(v), integer(w), word(w), integer(v), word(v)]);
    let program = BTreeMap::from([(x, Change::Variable(y)), (y, Change::Variable(x))]);
    let numbers = BTreeMap::from([(x, IntegerTerm::var(y)), (y, IntegerTerm::var(x))]);
    let data = BTreeMap::new();
    let mut rewrite = TermRewrite::for_typed_variables(&program, &numbers, &data);
    let result = without_match_reduction(|| rewrite.substitute_proposition(&claim(x, y)));
    assert!(rewrite.refusal().is_none());
    assert_eq!(result, claim(y, x));
}

#[test]
fn guarded_prefix_uses_the_height_of_each_suffix_and_shadows_only_in_scope() {
    let _session = VerificationSession::enter();
    let (x, y, z) = (Variable(701), Variable(702), Variable(703));
    let claim = |v| predicate(vec![KernelTerm::variable(KernelType::Integer, v)]);
    let inner =
        quantifiers::close_forall(BinderName::default(), z, Sort::Integer, &claim(z)).unwrap();
    let tall = quantifiers::close_forall(BinderName::default(), x, Sort::Integer, &inner).unwrap();
    for second in [y, x] {
        let binders = [
            (
                BinderName::default(),
                x,
                Sort::Integer,
                Proposition::And(Box::new(claim(x)), Box::new(tall.clone())),
            ),
            (BinderName::default(), second, Sort::Integer, claim(second)),
        ];
        let body = claim(second);
        let batch = quantifiers::close_guarded_foralls(&binders, &body).unwrap();
        let separate = binders
            .iter()
            .rev()
            .fold(body, |after, (binder, v, sort, guard)| {
                let guarded = Proposition::Implies(Box::new(guard.clone()), Box::new(after));
                quantifiers::close_forall(binder.clone(), *v, sort.clone(), &guarded).unwrap()
            });
        assert_eq!(batch, separate);
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/proof/term_operations_tests.rs");
}

fn nested_mixed(c: Variable, x: Variable) -> KernelTerm {
    let guard = KernelTerm::variable(KernelType::Bool, c);
    let word = KernelTerm::variable(KernelType::Program(ProgramType::Int32), x);
    let choice = |a, b| KernelTerm::written_conditional([guard.clone(), a, b]).unwrap();
    let ptr = |n| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(n));
    let arguments = vec![
        word.clone(),
        choice(word, KernelTerm::int32_literal(8)),
        choice(ptr(851), ptr(852)),
    ];
    let call = |name: &str, args: Vec<KernelTerm>, result| {
        let sig = PureFunctionSignature::new(
            name.into(),
            args.iter().map(|v| v.ty().clone()).collect(),
            result,
        )
        .unwrap();
        KernelTerm::call(&sig, args).unwrap()
    };
    let number = call("number", arguments.clone(), KernelType::Integer);
    let datum = call(
        "pair",
        arguments.clone(),
        KernelType::Algebraic(AlgebraicType::parameter("Pair".into())),
    );
    let scalar = call(
        "real",
        arguments.clone(),
        KernelType::Program(ProgramType::Float64),
    );
    let logical = call("predicate", arguments, KernelType::Bool);
    call(
        "outer",
        vec![logical, number.clone(), datum, scalar, number],
        KernelType::Bool,
    )
}

fn without_export<T>(label: &str, op: impl FnOnce() -> T) -> T {
    let before = crate::omt_census::conversion_count();
    let result = op();
    assert_eq!(
        crate::omt_census::conversion_count(),
        before,
        "{label} exported a carrier"
    );
    result
}

#[test]
fn a_cold_boolean_storage_key_keeps_mixed_arguments_and_both_pointer_arms() {
    let _session = VerificationSession::enter();
    let (guard, value) = (Variable(803), Variable(804));
    let input = nested_mixed(guard, value);
    let other_guard = nested_mixed(Variable(805), value);
    let other_value = nested_mixed(guard, Variable(806));
    let ptr = |n| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(n));
    let read = |l, r| {
        let argument = KernelTerm::written_conditional([
            KernelTerm::variable(KernelType::Bool, guard),
            ptr(l),
            ptr(r),
        ])
        .unwrap();
        KernelTerm::fixture_call(KernelType::Bool, "read".into(), vec![argument])
    };
    let [left, swapped, distinct] = [read(810, 811), read(811, 810), read(810, 812)];
    without_export("cold Boolean storage", || {
        let key = input.condition_storage_key();
        assert_eq!(input.condition_storage_key(), key);
        assert_ne!(other_guard.condition_storage_key(), key);
        assert_ne!(other_value.condition_storage_key(), key);
        let key = left.condition_storage_key();
        assert_ne!(swapped.condition_storage_key(), key);
        assert_ne!(distinct.condition_storage_key(), key);
    });
}

#[test]
fn nested_mixed_calls_do_not_export_to_discover_inputs() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let (c, x, y) = (Variable(850), Variable(854), Variable(855));
    let input = nested_mixed(c, x);
    let goal =
        Proposition::condition_is(StoredConditionTerm::from_root(input.clone()).unwrap(), true);
    let captures = without_export("capture", || {
        let mut names = std::collections::BTreeSet::new();
        crate::kernel::reasoning::collect_proposition_capture_variables(&goal, &mut names);
        names
    });
    for expected in [x, c, Variable(851), Variable(852)] {
        assert!(
            captures.contains(&expected),
            "{expected:?} absent from {captures:?}"
        );
    }
    let key = without_export("alpha key", || {
        super::fact_keys::proposition_identity_key(&goal).unwrap()
    });
    let changed = nested_mixed(c, y);
    let changed_goal = Proposition::condition_is(
        StoredConditionTerm::from_root(changed.clone()).unwrap(),
        true,
    );
    assert_ne!(
        key,
        super::fact_keys::proposition_identity_key(&changed_goal).unwrap()
    );
    let word = |v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), v);
    let (from, to) = (word(x), word(y));
    without_export("typed replacement", || {
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.rewrite_operand(&input);
        assert!(rewrite.refusal().is_none());
        assert_eq!(result.unwrap(), changed);
    });
    without_export("no-op", || {
        let mut rewrite = TermRewrite::for_bits_checked(&to, &from);
        let result = rewrite.rewrite_operand(&input);
        assert!(rewrite.refusal().is_none());
        assert_eq!(result.unwrap().id(), input.id());
    });
}

#[test]
fn stored_program_rewriting_keeps_logical_values_and_complete_pointer_words() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let [c, x, y, addr, next] = [831, 832, 833, 834, 835].map(Variable);
    let word = |name| KernelTerm::variable(KernelType::Program(ProgramType::Int32), name);
    let (src, dst) = (word(x), word(y));
    let input = nested_mixed(c, x);
    let typed = Term::ProgramValue(
        RetainedProgramValue::from(ExecutionValue::Shared(input.clone())).into(),
    );
    for (from, to, expected) in [
        (&src, &dst, nested_mixed(c, y)),
        (&dst, &src, input.clone()),
    ] {
        let mut rewrite = TermRewrite::for_bits_checked(from, to);
        let Term::ProgramValue(result) = without_export("stored Bool", || rewrite.term(&typed))
        else {
            panic!("program value")
        };
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(rewrite.replaced_anything(), expected != input);
        assert_eq!(result.root(), Some(&expected));
    }

    let ptr = |id| Pointer::new(Address::symbolic(id), ProgramType::Int32Pointer);
    let wide = |name| MachineIntegerType::UInt64.symbolic_value(name);
    let tagged = |name, id| {
        ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(wide(name)),
            pointer: Box::new(ptr(id)),
            kind: PointerIntegerKind::Tagged,
        })
    };
    let source = StoredProgramValue::from(tagged(x, addr));
    let term = Term::ProgramValue(source.clone());
    let (a, b) = (ptr(addr), ptr(next));
    let (n, m) = (wide(x), wide(y));
    let (n, m) = (
        n.written_integer_root().unwrap().1,
        m.written_integer_root().unwrap().1,
    );
    for (mut rewrite, expected, changed) in [
        (
            TermRewrite::for_pointer_value_exact(&a, &b),
            tagged(x, next),
            true,
        ),
        (TermRewrite::for_bits_checked(n, m), tagged(y, addr), true),
        (TermRewrite::for_bits_checked(m, n), tagged(x, addr), false),
    ] {
        let Term::ProgramValue(result) =
            without_export("stored pointer word", || rewrite.term(&term))
        else {
            panic!("complete pointer word")
        };
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(rewrite.replaced_anything(), changed);
        assert!(!source.retained().has_pointer_integer_output());
        assert!(!result.retained().has_pointer_integer_output());
        // Compare the stored keys. Even for the no-op, leave the input cold.
        assert_eq!(result, StoredProgramValue::from(expected));
    }
    assert!(!source.retained().has_pointer_integer_output());
}

#[test]
fn stored_predicate_keys_select_logical_values_and_pointer_choices_directly() {
    use super::fact_keys::proposition_identity_key;
    let _session = VerificationSession::enter();
    let build = |c, x| {
        let guard = KernelTerm::variable(KernelType::Bool, c);
        let ptr =
            |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(id));
        let choice = KernelTerm::written_conditional([guard, ptr(906), ptr(907)]).unwrap();
        Proposition::Predicate {
            name: "accepts_stored".into(),
            arguments: [nested_mixed(c, x), choice]
                .into_iter()
                .map(|root| {
                    Term::ProgramValue(
                        RetainedProgramValue::from(ExecutionValue::Shared(root)).into(),
                    )
                })
                .collect(),
        }
    };
    let (c, x, y) = (Variable(903), Variable(904), Variable(905));
    let input = build(c, x);
    without_export("stored predicate key", || {
        let source = proposition_identity_key(&input).unwrap();
        assert_eq!(source, proposition_identity_key(&build(c, x)).unwrap());
        assert_ne!(source, proposition_identity_key(&build(y, x)).unwrap());
        assert_ne!(source, proposition_identity_key(&build(c, y)).unwrap());
    });
}

#[test]
fn stored_outputs_without_a_native_pointer_keep_the_unselected_choice() {
    use std::hash::{DefaultHasher, Hash, Hasher};
    fn hash(value: &impl Hash) -> u64 {
        let mut h = DefaultHasher::new();
        value.hash(&mut h);
        h.finish()
    }
    let _session = VerificationSession::enter();
    let ptr =
        |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(id));
    let guard = KernelTerm::variable(KernelType::Bool, Variable(908));
    let choice = |a, b| KernelTerm::written_conditional([guard.clone(), ptr(a), ptr(b)]).unwrap();
    let root = choice(909, 910);
    let stored =
        |root| StoredProgramValue::from(RetainedProgramValue::from(ExecutionValue::Shared(root)));
    let input = stored(root.clone());
    let same = stored(choice(909, 910));
    let swapped = stored(choice(910, 909));
    without_export("pointer choice storage", || {
        assert_eq!(input, same);
        assert_eq!(hash(&input), hash(&same));
        assert_ne!(input, swapped);
        assert_eq!(format!("{input:?}"), format!("{root:?}"));
    });
    // Debug output is allowed to ask for a native description. If that
    // description is unavailable, it still has the original typed root.
    let integer = KernelTerm::fixture_call(KernelType::Integer, "size".into(), vec![root.clone()]);
    let algebraic = KernelTerm::algebraic_call(
        AlgebraicType::parameter("T".into()),
        "item".into(),
        vec![(root, None)],
    );
    let n = StoredIntegerTerm::from_root(integer.clone()).unwrap();
    let item = StoredAlgebraicTerm::from_root(algebraic.clone()).unwrap();
    assert_eq!(format!("{n:?}"), format!("{integer:?}"));
    assert_eq!(format!("{item:?}"), format!("{algebraic:?}"));
    let argument = AlgebraicArgument::from_root(algebraic.clone());
    assert_eq!(format!("{argument:?}"), format!("{algebraic:?}"));
}

#[test]
fn captured_integer_calls_rebuild_only_the_selected_argument() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let [word, real, addr, other] = [836, 837, 838, 839].map(Variable);
    let pointer = |id| Pointer::new(Address::symbolic(id), ProgramType::Int32Pointer);
    let scalar = |id| KernelTerm::variable(KernelType::Program(ProgramType::Float32), id);
    let numeric = |id| MachineIntegerType::UInt64.symbolic_value(id);
    let build = |n, f, p| {
        SharedPureApplication::intern_declared(
            "captured_rewrite".into(),
            vec![
                PureFunctionArgument::from(ProgramValue::PointerInteger(PointerIntegerValue {
                    numeric: Box::new(numeric(n)),
                    pointer: Box::new(pointer(Variable(840))),
                    kind: PointerIntegerKind::Tagged,
                })),
                PureFunctionArgument::from(KernelFloatType::Float32.retain(scalar(f))),
                PureFunctionArgument::from(ProgramValue::Pointer(pointer(p))),
                PureFunctionArgument::Integer(IntegerTerm::constant_i64(11).into()),
            ],
            DeclaredResultType::declared(KernelType::Integer),
        )
    };
    let source = build(word, real, addr);
    let input = SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(source.clone()));
    let (a, b) = (pointer(addr), pointer(other));
    let (x, y) = (scalar(real), scalar(other));
    let (n, m) = (numeric(word), numeric(other));
    let (n, m) = (
        n.written_integer_root().unwrap().1,
        m.written_integer_root().unwrap().1,
    );
    for (mut rewrite, expected, selected) in [
        (
            TermRewrite::for_pointer_value_exact(&a, &b),
            build(word, real, other),
            None,
        ),
        (
            TermRewrite::for_float_exact(
                FloatOperandView::Shared(&x),
                FloatOperandView::Shared(&y),
            ),
            build(word, other, addr),
            Some(1),
        ),
        (
            TermRewrite::for_bits_checked(n, m),
            build(other, real, addr),
            Some(0),
        ),
        (TermRewrite::for_bits_checked(m, n), source.clone(), None),
    ] {
        let output = without_export("captured call", || rewrite.integer_value(&input));
        assert_eq!(rewrite.refusal(), None);
        let result = output.root().captured_machine_application().unwrap();
        assert_eq!(result.id(), expected.id());
        assert_eq!(result.declared().get(), source.declared().get());
        assert_eq!(rewrite.replaced_anything(), source.id() != expected.id());
        if source.id() == expected.id() {
            assert_eq!(result.payload_id(), source.payload_id());
        }
        for i in 0..2 {
            let before = source.written_scalar_argument(i).unwrap();
            let after = result.written_scalar_argument(i).unwrap();
            assert_eq!(before.same_producer(after), selected != Some(i));
            for call in [&source, result] {
                assert!(!call.has_written_scalar_argument_output(i));
                assert!(!call.has_native_call_output());
            }
        }
    }
}

#[test]
fn a_guard_replacement_keeps_every_call_and_branch_type() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let (c, d, x) = (Variable(860), Variable(861), Variable(862));
    let [from, to] = [c, d].map(|v| KernelTerm::variable(KernelType::Bool, v));
    let input = nested_mixed(c, x);
    let expected = nested_mixed(d, x);
    let mut rewrite = TermRewrite::for_condition_operands(
        BooleanOperandView::Shared(&from),
        BooleanOperandView::Shared(&to),
    );
    let result = rewrite.rewrite_operand(&input);
    assert!(rewrite.refusal().is_none());
    assert_eq!(result.unwrap(), expected);
}

#[test]
fn typed_integer_call_in_a_fold_does_not_require_a_pointer_descriptor() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let word = |v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(v));
    let integer = |v| KernelTerm::variable(KernelType::Integer, Variable(v));
    let pointer =
        |v| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(v));
    let choice = KernelTerm::written_conditional([
        KernelTerm::variable(KernelType::Bool, Variable(891)),
        pointer(892),
        pointer(893),
    ])
    .unwrap();
    let score = |n| {
        let args = vec![integer(890), word(n), choice.clone()];
        let signature = PureFunctionSignature::new(
            "score".into(),
            args.iter().map(|t| t.ty().clone()).collect(),
            KernelType::Integer,
        )
        .unwrap();
        KernelTerm::call(&signature, args).unwrap()
    };
    let build = |n| {
        KernelFold::new(
            KernelFoldIndex::Integer,
            Variable(890),
            Variable(894),
            [
                KernelTerm::integer_literal(0.into()),
                KernelTerm::integer_literal(4.into()),
                score(n),
                score(n),
            ],
        )
        .unwrap()
    };
    let before = build(890);
    let [source, target] = [890, 895].map(word);
    without_export("typed fold", || {
        let shared = SharedIntegerTerm::from_operand(&before.clone().into_term()).unwrap();
        assert!(super::fact_keys::integer_fold_alpha_key(&shared).is_some());
        let mut rewrite = TermRewrite::for_bits_checked(&source, &target);
        let changed = rewrite.retained_fold(&before).unwrap();
        assert_eq!(changed.into_term(), build(895).into_term());
        assert_eq!(rewrite.refusal(), None);
    });
}

#[test]
fn an_integer_rewrite_preserves_typed_calls_under_arithmetic_and_casts() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let (c, x, y) = (Variable(920), Variable(921), Variable(922));
    let number = |v| nested_mixed(c, v).children()[1].clone();
    let input = KernelTerm::variable(KernelType::Integer, Variable(923));
    let plus_one = |v| {
        KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![v, KernelTerm::integer_literal(1.into())],
        )
        .unwrap()
    };
    let conditional = |n| {
        KernelTerm::integer_if_raw([
            KernelTerm::variable(KernelType::Bool, c),
            plus_one(n),
            KernelTerm::integer_literal(9.into()),
        ])
    };
    let claim = |v| equation(conditional(v), KernelTerm::integer_literal(17.into()));
    let cast =
        |v| KernelTerm::integer_to_machine(MachineIntegerType::Int32, conditional(v)).unwrap();
    for (source, target) in [(input, number(x)), (number(x), number(y))] {
        let premise = equation(source.clone(), target.clone());
        let goal = claim(source.clone());
        let expected = claim(target.clone());
        let store = PureFactStore::from_ordered(std::slice::from_ref(&premise));
        assert_eq!(
            store
                .check_equality_rewrite(&goal, &premise)
                .unwrap()
                .proposition(),
            &expected
        );
        let [from, to] = [&source, &target].map(|t| SharedIntegerTerm::from_operand(t).unwrap());
        let (original, changed) = (cast(source), cast(target));
        without_export("Integer rewrite below a cast", || {
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let result = rewrite.rewrite_operand(&original);
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(result, Some(changed));
        });
    }
    let word = |v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), v);
    let premise = equation(word(x), word(y));
    let store = PureFactStore::from_ordered(std::slice::from_ref(&premise));
    let rewritten = store
        .check_equality_rewrite(&claim(number(x)), &premise)
        .unwrap();
    assert_eq!(rewritten.proposition(), &claim(number(y)));
}

#[test]
fn an_exact_integer_source_under_a_fold_respects_the_index_carrier() {
    use super::term_rewrite::{RewriteRefusal, TermRewrite};
    let _session = VerificationSession::enter();
    let x = Variable(931);
    let source = nested_mixed(Variable(930), x).children()[1].clone();
    let replacement = KernelTerm::integer_literal(4.into());
    let fold = |index, item, body| {
        let bound = |n: u32| match index {
            KernelFoldIndex::Integer => KernelTerm::integer_literal(n.into()),
            _ => KernelTerm::int32_literal(n),
        };
        KernelFold::new(
            index,
            Variable(932),
            item,
            [
                bound(0),
                bound(8),
                KernelTerm::integer_literal(0.into()),
                body,
            ],
        )
        .unwrap()
    };
    let [from, to] = [&source, &replacement].map(|t| SharedIntegerTerm::from_operand(t).unwrap());
    without_export("Integer source at a fold", || {
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        let input = fold(KernelFoldIndex::Integer, x, source.clone());
        let result = rewrite.retained_fold(&input).unwrap();
        assert_eq!(
            result.into_term(),
            fold(KernelFoldIndex::Integer, x, replacement.clone()).into_term()
        );
        assert_eq!(rewrite.refusal(), None);
        let mut blocked = TermRewrite::for_integer_exact(&from, &to);
        let input = fold(KernelFoldIndex::Int32, x, source.clone());
        assert_eq!(
            blocked.retained_fold(&input),
            Err(RewriteRefusal::UnsupportedScope)
        );
    });
}

#[test]
fn integer_match_identity_visits_a_typed_scrutinee_without_boxing_it() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let (flag, x, y) = (Variable(940), Variable(941), Variable(942));
    let ty = KernelMatch::test_scrutinee(vec![]).algebraic_type;
    let build = |v| {
        let args = nested_mixed(flag, v).children()[1].children().to_vec();
        let signature = PureFunctionSignature::new(
            "select".into(),
            args.iter().map(|arg| arg.ty().clone()).collect(),
            KernelType::Algebraic(ty.clone()),
        )
        .unwrap();
        let scrutinee = KernelTerm::call(&signature, args).unwrap();
        let result = KernelMatch::test_arm(
            scrutinee,
            vec![],
            BindingNames::default(),
            KernelTerm::variable(KernelType::Integer, Variable(943)),
        );
        SharedIntegerTerm::from_operand(&result.into_term()).unwrap()
    };
    let [before, after] = [x, y].map(build);
    let [from, to] =
        [x, y].map(|v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), v));
    without_export("Integer match identity", || {
        assert_ne!(before.id(), after.id());
        assert!(TermRewrite::reduce_known_integer_match(&before).is_none());
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let mapped = rewrite.rewrite_operand(before.root());
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(mapped.as_ref(), Some(after.root()));
        assert_eq!(after.to_stored().root(), Some(after.root()));
    });

    without_export("spec contents and reservation", || {
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let source = SpecIntegerExpression::Term(before.clone().into());
        let expected = SpecIntegerExpression::Term(after.clone().into());
        assert_eq!(rewrite.spec_integer_expression(&source).unwrap(), expected);
    });

    // Reusing the machine item's number for a mathematical Integer
    // neither captures that occurrence nor hides it from freshening.
    let (accumulator, item) = (Variable(944), Variable(943));
    let fold = KernelFold::new(
        KernelFoldIndex::Int32,
        accumulator,
        item,
        [
            KernelTerm::int32_literal(0),
            KernelTerm::int32_literal(3),
            KernelTerm::integer_literal(0.into()),
            before.root().clone(),
        ],
    )
    .unwrap()
    .into_term();
    let fold = SharedIntegerTerm::from_operand(&fold).unwrap();
    let native = IntegerTerm::Negate(fold.clone());
    let stored = Term::Integer(fold.to_stored());
    let goal = Proposition::Equal(stored.clone(), stored);
    let spec = SpecIntegerExpression::Term(fold.into());
    without_export("match under a fold", || {
        use crate::kernel::reasoning::{
            collect_integer_binder_variables, collect_integer_carrier_variables,
            collect_proposition_bound_variables, collect_spec_integer_bound_variables,
        };
        use std::collections::BTreeSet;
        let mut reserved = BTreeSet::new();
        collect_proposition_bound_variables(&goal, &mut reserved);
        assert!(reserved.contains(&item), "{reserved:?}");
        let mut integers = BTreeSet::new();
        let mut machines = BTreeSet::new();
        collect_integer_binder_variables(&native, &mut integers, &mut machines);
        assert_eq!(integers, BTreeSet::from([accumulator]));
        assert_eq!(machines, BTreeSet::from([item]));
        let mut carriers = BTreeSet::new();
        collect_integer_carrier_variables(&native, &mut carriers);
        assert_eq!(carriers, BTreeSet::from([item, accumulator]));
        let mut all = BTreeSet::new();
        collect_spec_integer_bound_variables(&spec, &mut all);
        assert!(carriers.is_subset(&all), "{all:?}");
    });
}

#[test]
fn moving_the_cell_of_a_pointer_argument_keeps_its_read_point() {
    use super::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let [x, y] = [9901, 9902].map(|id| {
        Pointer::new(
            Address::symbolic(Variable(id)),
            ProgramType::Int32PointerPointer,
        )
    });
    let memory = SymbolicMemory::new().store(
        y.address().clone(),
        ProgramValue::pointer(Address::symbolic(Variable(9903))),
    );
    let point = ProgramPoint::starting_at(&memory);
    let read = |point: &ProgramPoint, cell: &Pointer| {
        let ProgramValue::Pointer(value) =
            point.symbolic_pointer_version_load(cell.address(), ProgramType::Int32Pointer)
        else {
            panic!("expected a pointer-valued read")
        };
        KernelTerm::retained_pointer_read(&value).unwrap()
    };
    let before = read(&point, &x);
    let after = read(&point, &y);
    let later = memory.store(
        y.address().clone(),
        ProgramValue::pointer(Address::symbolic(Variable(9904))),
    );
    fn parts(term: &KernelTerm) -> (&SharedPointer, &ProgramPoint, &SharedAddress) {
        let KernelTermNode::PointerRead {
            value,
            point,
            address,
        } = term.node()
        else {
            panic!("expected the pointer read producer")
        };
        (value, point, address)
    }
    let newer = read(&ProgramPoint::starting_at(&later), &y);
    assert_ne!(parts(&after).1.read_key(), parts(&newer).1.read_key());
    let call =
        |arg| KernelTerm::fixture_call(KernelType::Bool, "at".into(), vec![arg, after.clone()]);
    let input = call(before);
    let mut rewrite = TermRewrite::for_pointer_value_exact(&x, &y);
    let changed = rewrite.rewrite_operand(&input).unwrap();
    // Each pointer formation can allocate a distinct SharedPointer.
    // Compare the entire payload and the read producer independently.
    let (value, site, cell) = parts(&changed.children()[0]);
    let expected = parts(&after);
    assert!(value.same_source_payload(expected.0));
    assert_eq!(site.read_key(), expected.1.read_key());
    assert_eq!(cell, expected.2);
    assert_eq!(changed.children()[1].id(), input.children()[1].id());
    assert_eq!(rewrite.refusal(), None);
}

#[test]
fn read_arguments_visit_the_cell_and_keep_the_decoding_and_version() {
    use super::{fact_keys::proposition_identity_key, term_rewrite::TermRewrite};
    use crate::kernel::primitives::structure::{Head, Payload};
    let _session = VerificationSession::enter();
    let [a, b] = [Variable(99100), Variable(99101)].map(Address::symbolic);
    let memory = SymbolicMemory::new();
    let at = ProgramPoint::starting_at(&memory).for_exact_read();
    let later = memory.store(b.clone(), crate::kernel::test_terms::int32_literal_value(7));
    let next = ProgramPoint::starting_at(&later).for_exact_read();
    let inputs = |at: &ProgramPoint, cell: &Address| {
        [
            KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                at,
                cell,
                LoadKind::Int32,
            )
            .unwrap(),
            KernelTerm::float_read(KernelFloatType::Float32, at.clone(), cell.shared().clone()),
            KernelTerm::algebraic_read(
                AlgebraicType::parameter("T".into()),
                at.clone(),
                cell.shared().clone(),
            ),
        ]
    };
    let key = |term: &KernelTerm| proposition_identity_key(&predicate(vec![term.clone()])).unwrap();
    let destination = inputs(&at, &b);
    for ((input, expected), later) in inputs(&at, &a)
        .iter()
        .zip(&destination)
        .zip(inputs(&next, &b))
    {
        let Head::Input(Payload::Read(read)) = input.node().layer().head else {
            panic!("read")
        };
        let (point, cell, kind) = read.parts(input.ty());
        assert_eq!(point, &at);
        assert_eq!(cell, a.shared());
        assert_ne!(key(input), key(expected));
        assert_ne!(key(&later), key(expected));
        let call = |arg| {
            KernelTerm::fixture_call(
                KernelType::Bool,
                "observer".into(),
                vec![arg, later.clone()],
            )
        };
        let source = call(input.clone());
        let mut rewrite = TermRewrite::for_pointer_exact(&a, &b);
        let output = rewrite.rewrite_operand(&source).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(output.children()[1].id(), later.id());
        let first = &output.children()[0];
        let Head::Input(Payload::Read(changed)) = first.node().layer().head else {
            panic!("read result")
        };
        assert_eq!(changed.parts(first.ty()), (&at, b.shared(), kind));
        assert_eq!(key(first), key(expected));
    }
}

#[test]
fn predicate_fields_retain_mixed_calls_without_a_native_application() {
    use super::{fact_keys::proposition_identity_key, term_rewrite::TermRewrite};
    let _session = VerificationSession::enter();
    let ptr = |n| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(n));
    let word = |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id));
    let build = |id, left| {
        let choice = KernelTerm::written_conditional([
            KernelTerm::variable(KernelType::Bool, Variable(1080)),
            left,
            ptr(1082),
        ])
        .unwrap();
        let number = KernelTerm::fixture_call(
            KernelType::Integer,
            "number".into(),
            vec![choice.clone(), word(id)],
        );
        let item = KernelTerm::algebraic_call(
            AlgebraicType::parameter("T".into()),
            "item".into(),
            vec![(number.clone(), None), (choice.clone(), None)],
        );
        Proposition::Predicate {
            name: "accepts".into(),
            arguments: vec![
                Term::Integer(StoredIntegerTerm::from_root(number).unwrap()),
                Term::Algebraic(StoredAlgebraicTerm::from_root(item).unwrap()),
            ],
        }
    };
    let source = build(1083, ptr(1081));
    let target = build(1084, ptr(1081));
    let replacement = Address::symbolic(Variable(1085));
    let moved = build(
        1083,
        KernelTerm::shared_pointer_value(
            Pointer::new(replacement.clone(), ProgramType::Int32Pointer)
                .shared()
                .clone(),
        ),
    );
    let (from, to) = (word(1083), word(1084));
    without_export("predicate fields", || {
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let changed = rewrite.proposition(&source);
        assert_eq!(rewrite.refusal(), None);
        let expected = proposition_identity_key(&target).unwrap();
        assert_ne!(proposition_identity_key(&source).unwrap(), expected);
        assert_eq!(proposition_identity_key(&changed).unwrap(), expected);
        let fields = |p: &Proposition| {
            let Proposition::Predicate { arguments, .. } = p else {
                panic!("predicate")
            };
            let [Term::Integer(number), Term::Algebraic(item)] = arguments.as_slice() else {
                panic!("fields")
            };
            [number.root().unwrap().id(), item.root().unwrap().id()]
        };
        assert_eq!(fields(&changed), fields(&target));
        let Proposition::Predicate { name, arguments } = &source else {
            unreachable!()
        };
        let [Term::Integer(n), Term::Algebraic(a)] = arguments.as_slice() else {
            unreachable!()
        };
        let datatype = a.root().unwrap();
        let slots = [
            PureFunctionArgument::Integer(n.clone().into_shared()),
            PureFunctionArgument::Algebraic(AlgebraicArgument::from_root(datatype.clone())),
        ]
        .map(KernelTerm::observed_written_argument_for_test);
        assert!(datatype.algebraic_syntax_equal(&slots[1]));
        let mut transport = TermRewrite::for_bits_checked(&from, &to);
        assert_eq!(
            slots
                .each_ref()
                .map(|slot| transport.rewrite_operand(slot).unwrap().id()),
            fields(&target)
        );
        assert_eq!(transport.refusal(), None);
        let substitution = |from| Proposition::Predicate {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|term| {
                    crate::kernel::reasoning::substitute_bitvector_variable_in_term(
                        term,
                        Variable(from),
                        &to,
                    )
                })
                .collect(),
        };
        assert_eq!(fields(&substitution(1083)), fields(&target));
        assert_eq!(fields(&substitution(1099)), fields(&source));
        let point_to = |id| {
            crate::kernel::reasoning::substitute_pointer_variable_in_proposition(
                &source,
                Variable(id),
                &replacement,
            )
        };
        let changed = point_to(1081);
        let expected = proposition_identity_key(&moved).unwrap();
        assert_ne!(proposition_identity_key(&source).unwrap(), expected);
        assert_eq!(proposition_identity_key(&changed).unwrap(), expected);
        // Each rebuilt pointer can have its own allocation. Check the
        // complete payload as well as the semantic key of the enclosing call.
        let Proposition::Predicate { arguments, .. } = &changed else {
            unreachable!()
        };
        let [Term::Integer(number), Term::Algebraic(item)] = arguments.as_slice() else {
            unreachable!()
        };
        let item = item.root().unwrap().children();
        let expected = Pointer::new(replacement.clone(), ProgramType::Int32Pointer);
        for choice in [
            &number.root().unwrap().children()[0],
            &item[0].children()[0],
            &item[1],
        ] {
            let [_, yes, no] = choice.children() else {
                panic!("pointer choice")
            };
            assert!(
                yes.pointer_payload()
                    .unwrap()
                    .same_source_payload(expected.shared())
            );
            assert_eq!(*no, ptr(1082));
        }
        assert_eq!(fields(&point_to(1099)), fields(&source));
    });
}

#[test]
fn an_algebraic_equality_can_itself_contain_a_conditional_pointer() {
    use super::term_rewrite::{RewriteRefusal, TermRewrite};
    let _session = VerificationSession::enter();
    let (guard, x, y) = (Variable(1111), Variable(1112), Variable(1113));
    let [left, right] = [x, y].map(|v| nested_mixed(guard, v).children()[2].clone());
    let ty = left.ty().clone();
    let store = |root| StoredAlgebraicTerm::from_root(root).unwrap();
    let [source, replacement] = [left.clone(), right.clone()].map(store);
    let premise = Proposition::Equal(
        Term::Algebraic(source.clone()),
        Term::Algebraic(replacement.clone()),
    );
    let equation = |arg: KernelTerm| {
        let KernelType::Algebraic(result) = &ty else {
            unreachable!()
        };
        let parent = KernelTerm::algebraic_call(result.clone(), "wrap".into(), vec![(arg, None)]);
        let other = KernelTerm::variable(ty.clone(), Variable(1114));
        Proposition::Equal(
            Term::Algebraic(store(parent)),
            Term::Algebraic(store(other)),
        )
    };
    let goal = equation(left.clone());
    let expected = equation(right);
    let facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
    without_export("stored algebraic equality", || {
        assert_eq!(
            facts.algebraic_equalities_mentioning(&goal),
            std::slice::from_ref(&premise)
        );
        assert!(
            PureFactStore::from_ordered(&[])
                .check_equality_rewrite(&goal, &premise)
                .is_err()
        );
        let result = facts.check_equality_rewrite(&goal, &premise).unwrap();
        assert_eq!(result.proposition(), &expected);
        assert!(TermRewrite::normalize_algebraic(&source).is_none());
    });

    // The same spelling at a bound occurrence is not the cited source.
    let symbol = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
    let scope = KernelMatch::test_arm(
        KernelTermImport::default().algebraic(&symbol),
        vec![KernelTerm::variable(
            KernelType::Program(ProgramType::Int32),
            x,
        )],
        BindingNames::default(),
        left,
    )
    .into_term();
    without_export("bound input of a composite source", || {
        let mut rewrite = TermRewrite::for_stored_algebraic(&source, &replacement);
        let output = rewrite.rewrite_operand(&scope);
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert!(output.is_none());
    });
}

#[test]
fn datatype_reflexivity_and_disequality_keep_opaque_call_arguments() {
    let _session = VerificationSession::enter();
    let value = |right| {
        let ptr =
            |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32Pointer), Variable(id));
        let choice = KernelTerm::written_conditional([
            KernelTerm::variable(KernelType::Bool, Variable(1131)),
            ptr(1132),
            ptr(right),
        ])
        .unwrap();
        let result = AlgebraicType::parameter("Item".into());
        let inner =
            KernelTerm::algebraic_call(result.clone(), "select".into(), vec![(choice, None)]);
        let call = KernelTerm::algebraic_call(result, "wrap".into(), vec![(inner, None)]);
        Term::Algebraic(StoredAlgebraicTerm::from_root(call).unwrap())
    };
    let same = Proposition::Equal(value(1133), value(1133));
    let other = Proposition::Equal(value(1133), value(1134));
    let facts = PureFactContext::new();
    without_export("opaque datatype call", || {
        assert!(facts.proves_exact(&same));
        assert!(!crate::kernel::reasoning::solve_builtin_prop(&other));
        for goal in [&same, &other] {
            assert!(!crate::kernel::reasoning::disprove_builtin_prop(goal));
        }
    });
    assert!(!facts.proves_exact(&other));
}

#[test]
fn datatype_call_reflexivity_checks_imported_fields_and_selected_carriers() {
    let _session = VerificationSession::enter();
    let ty = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)])
        .algebraic_type;
    for valid in [false, true] {
        let field = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: if valid {
                    vec![AlgebraicValue::Program(
                        crate::kernel::test_terms::int32_literal_value(2),
                    )]
                } else {
                    Vec::new()
                },
            },
        };
        let written = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "checked".into(),
                arguments: vec![
                    PureFunctionArgument::algebraic(field),
                    PureFunctionArgument::from(crate::kernel::test_terms::int32_literal_value(3)),
                ],
            },
        };
        let root = KernelTermImport::default().algebraic(&written);
        let shared = Term::Algebraic(StoredAlgebraicTerm::from_root(root).unwrap());
        let native = Term::Algebraic(written.into());
        for (a, b) in [
            (&shared, &shared),
            (&native, &shared),
            (&shared, &native),
            (&native, &native),
        ] {
            let goal = Proposition::Equal(a.clone(), b.clone());
            assert_eq!(crate::kernel::reasoning::solve_builtin_prop(&goal), valid);
            assert!(!crate::kernel::reasoning::disprove_builtin_prop(&goal));
        }
    }
}

#[test]
fn datatype_rewrite_matches_a_fresh_array_argument_only_at_its_selected_point() {
    let _session = VerificationSession::enter();
    let ty = AlgebraicType::parameter("View".into());
    let address = Address::symbolic(Variable(1140));
    let memory = SymbolicMemory::new();
    let later = memory.clone().store(
        address.clone(),
        crate::kernel::test_terms::int32_literal_value(1),
    );
    let view = |memory: &SymbolicMemory| {
        let pointer = Pointer::new(address.clone(), ProgramType::Int32Pointer);
        let array = KernelTerm::shared_array_reference(
            Some(ProgramPoint::of_memory(memory)),
            KernelTerm::shared_pointer_value(pointer.shared().clone()),
            ProgramType::Int32,
        )
        .unwrap();
        KernelTerm::algebraic_call(ty.clone(), "view".into(), vec![(array, None)])
    };
    let term = |root| Term::Algebraic(StoredAlgebraicTerm::from_root(root).unwrap());
    let source = view(&memory);
    let same = view(&memory);
    let changed = view(&later);
    let replacement = term(KernelTerm::variable(
        KernelType::Algebraic(ty),
        Variable(1141),
    ));
    let premise = Proposition::Equal(term(source.clone()), replacement.clone());
    let facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
    without_export("array argument", || {
        assert!(source.algebraic_syntax_equal(&same));
        assert!(!source.algebraic_syntax_equal(&changed));
        let goal = Proposition::Equal(term(same), term(changed.clone()));
        let result = facts.check_equality_rewrite(&goal, &premise).unwrap();
        assert_eq!(
            result.proposition(),
            &Proposition::Equal(replacement, term(changed))
        );
    });
}

#[test]
fn address_rewrite_keeps_the_domain_of_a_pointer_inside_a_datatype_argument() {
    let _session = VerificationSession::enter();
    let from = Address::symbolic(Variable(1150));
    let to = Address::symbolic(Variable(1151));
    let premise =
        Proposition::condition_is(StoredConditionTerm::written_address_equal(&from, &to), true);
    let facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
    let pointer = Pointer::new(from.clone(), ProgramType::Int32Pointer);
    let moved = pointer.clone().with_address(to.clone());
    let other = Pointer::new(to, ProgramType::Int32Pointer);
    assert_ne!(moved.provenance(), other.provenance());
    let ty = AlgebraicType::parameter("Owner".into());
    let inner = nested_mixed(Variable(1152), Variable(1153)).children()[2].clone();
    let equation = |pointer: &Pointer, stored| {
        let argument = KernelTerm::algebraic_call(
            ty.clone(),
            "link".into(),
            vec![
                (
                    KernelTerm::shared_pointer_value(pointer.shared().clone()),
                    None,
                ),
                (inner.clone(), None),
            ],
        );
        let outer = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "outer".into(),
                arguments: vec![PureFunctionArgument::Algebraic(
                    AlgebraicArgument::from_root(argument),
                )],
            },
        };
        let left = if stored {
            StoredAlgebraicTerm::from_root(KernelTermImport::default().algebraic(&outer)).unwrap()
        } else {
            outer.into()
        };
        Proposition::Equal(
            Term::Algebraic(left),
            Term::Algebraic(
                AlgebraicTerm {
                    algebraic_type: ty.clone(),
                    node: AlgebraicTermNode::Variable(Variable(1154)),
                }
                .into(),
            ),
        )
    };
    for stored in [false, true] {
        let goal = equation(&pointer, stored);
        let expected = equation(&moved, stored);
        let different_domain = equation(&other, stored);
        without_export("address inside datatype", || {
            let result = facts.check_equality_rewrite(&goal, &premise).unwrap();
            assert_eq!(result.proposition(), &expected);
            assert_ne!(result.proposition(), &different_domain);
        });
    }
}

#[test]
fn datatype_conditions_and_resource_fields_keep_the_same_typed_operands() {
    use super::fact_keys::memory_erased_proposition_key;
    use super::term_rewrite::TermRewrite;
    use crate::kernel::primitives::StoredResourceField;
    use crate::kernel::reasoning::{
        substitute_bitvector_variable_in_common_condition,
        substitute_bitvector_variable_in_resource,
    };
    let _session = VerificationSession::enter();
    let guard = Variable(1160);
    let [from, to] = [Variable(1161), Variable(1162)];
    let [a, b] = [from, to].map(|x| nested_mixed(guard, x).children()[2].clone());
    let [source, target] =
        [from, to].map(|x| KernelTerm::variable(KernelType::Program(ProgramType::Int32), x));
    let other = KernelTerm::variable(a.ty().clone(), Variable(1163));
    let [initial, expected] =
        [&a, &b].map(|term| KernelTerm::algebraic_equal_raw([term.clone(), other.clone()]));
    let condition = |root: &KernelTerm| {
        Proposition::condition_is(StoredConditionTerm::from_root(root.clone()).unwrap(), false)
    };
    let resource = Resource::Token {
        name: "typed_field".into(),
        arguments: ResourceFieldValues::from_stored([StoredResourceField::Algebraic(a.clone())]),
    };
    without_export("datatype fact admission", || {
        let field = StoredConditionTerm::from_root(initial.clone()).unwrap();
        let empty = PureFactContext::new();
        assert_eq!(empty.decide_boolean_operand(field.operand_view()), None);
        for truth in [true, false] {
            let facts = empty.clone().assume_condition(field.clone(), truth);
            assert_eq!(
                facts.decide_boolean_operand(field.operand_view()),
                Some(truth)
            );
            assert_eq!(empty.decide_boolean_operand(field.operand_view()), None);
        }
    });
    without_export("datatype condition", || {
        let goal = condition(&initial);
        let mut rewrite = TermRewrite::for_bits_checked(&source, &target);
        let mapped = rewrite.proposition(&goal);
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(mapped, condition(&expected));
        assert!(memory_erased_proposition_key(&mapped) != memory_erased_proposition_key(&goal));
        let result = substitute_bitvector_variable_in_common_condition(&initial, from, &target);
        assert_eq!(result, Some(expected));
    });
    without_export("resource field", || {
        let Resource::Token { arguments, .. } =
            substitute_bitvector_variable_in_resource(&resource, from, &target)
        else {
            panic!("expected token")
        };
        let Some(StoredResourceField::Algebraic(field)) = arguments.stored_field(0) else {
            panic!("expected retained datatype")
        };
        assert_eq!(field, b);
    });
}

#[test]
fn a_typed_constructor_survives_a_refused_native_integer_projection() {
    use super::term_rewrite::TermRewrite;
    use crate::kernel::primitives::KernelConstructor;
    let _session = VerificationSession::enter();
    let ty = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]).algebraic_type;
    let make = |variable| {
        let integer = nested_mixed(Variable(1170), variable).children()[1].clone();
        let mut builder = KernelConstructor::select(&ty, "Arm", 1).unwrap();
        builder.push(integer, |_, _, _| None).unwrap();
        builder.finish().unwrap().into_term()
    };
    let word = |name| KernelTerm::variable(KernelType::Program(ProgramType::Int32), name);
    let [x, y] = [Variable(1171), Variable(1172)];
    let (from, to) = (word(x), word(y));
    let original = make(x);
    let expected = make(y);
    let stored = StoredAlgebraicTerm::from_root(original.clone()).unwrap();
    assert!(stored.native_constructor().is_none());
    without_export("constructor with an Integer call", || {
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        assert_eq!(rewrite.rewrite_operand(&original), Some(expected));
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(stored.root(), Some(&original));
    });
}
