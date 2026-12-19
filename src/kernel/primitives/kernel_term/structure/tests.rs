use super::*;
use crate::kernel::{KernelFoldIndex, VerificationSession};

fn variable(ty: KernelType, id: u64) -> KernelTerm {
    KernelTerm::variable(ty, Variable(id))
}

fn pair(x: KernelTerm) -> KernelTerm {
    KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![x.clone(), x]).unwrap()
}

#[test]
fn a_repeated_slot_is_one_scoped_node_and_two_occurrences() {
    let _session = VerificationSession::enter();
    let x = variable(KernelType::Integer, 41);
    let term = pair(x.clone());
    for (visits, expected) in [(Visits::Scoped, 1), (Visits::Occurrences, 2)] {
        let mut count = 0;
        term.visit_slots(visits, |t, _| {
            count += usize::from(t == &x);
            Ok(Step::Descend)
        })
        .unwrap();
        assert_eq!(count, expected);
    }
    let mut seen = vec![];
    term.visit_slots(Visits::Occurrences, |t, _| {
        seen.push(t.id());
        Ok(if t == &x {
            Step::Break(())
        } else {
            Step::Descend
        })
    })
    .unwrap();
    assert_eq!(seen, [term.id(), x.id()]);

    let y = variable(KernelType::Integer, 42);
    let replacement = pair(y);
    let mut calls = 0;
    let changed = term
        .transform(|t, _| {
            calls += 1;
            Ok((t == &x).then(|| replacement.clone()))
        })
        .unwrap();
    assert_eq!(changed, pair(replacement));
    assert_eq!(calls, 2);
}

#[test]
fn a_shared_child_is_bound_only_on_the_body_edge() {
    let _session = VerificationSession::enter();
    let x = variable(KernelType::Integer, 41);
    let y = variable(KernelType::Integer, 42);
    let fold = KernelFold::new(
        KernelFoldIndex::Integer,
        Variable(41),
        Variable(42),
        [x.clone(), y.clone(), x.clone(), pair(x.clone())],
    )
    .unwrap()
    .into_term();
    let mut contexts = vec![];
    let changed = fold
        .transform(|t, scope| {
            if t == &x {
                contexts.push(scope.position(Variable(41), BindingCarrier::Integer));
                assert_eq!(scope.position(Variable(41), BindingCarrier::Program), None);
                if scope.frame().is_none() {
                    return Ok(Some(y.clone()));
                }
            }
            Ok(None)
        })
        .unwrap();
    assert_eq!(contexts, [None, Some(0)]);
    assert_eq!(changed.children(), [y.clone(), y.clone(), y, pair(x)]);
    let mut count = 0;
    let error = fold.transform(|_, _| {
        count += 1;
        if count == 4 {
            Err(WalkError::Work)
        } else {
            Ok(None)
        }
    });
    assert_eq!(error, Err(WalkError::Work));
    assert_eq!(fold.transform(|_, _| Ok(None)).unwrap().id(), fold.id());
}

#[test]
fn changing_a_guard_never_selects_an_arm_or_changes_the_result_type() {
    let _session = VerificationSession::enter();
    let guard = variable(KernelType::Bool, 40);
    let truth = KernelTerm::boolean_literal(true);
    for ty in [
        KernelType::Integer,
        KernelType::Bool,
        KernelType::Program(ProgramType::Int32),
        KernelType::Program(ProgramType::Float32),
        KernelType::Program(ProgramType::Int32Pointer),
        KernelType::Algebraic(AlgebraicType::parameter("T".into())),
    ] {
        let yes = variable(ty.clone(), 41);
        let no = variable(ty.clone(), 42);
        let choice =
            KernelTerm::written_conditional([guard.clone(), yes.clone(), no.clone()]).unwrap();
        assert_eq!(
            choice.rebuild(choice.children().to_vec()).unwrap().id(),
            choice.id()
        );
        assert!(choice.rebuild(vec![yes.clone(), no.clone()]).is_none());
        for i in 0..3 {
            let mut args = choice.children().to_vec();
            args[i] = if i == 0 {
                truth.clone()
            } else {
                variable(ty.clone(), 43)
            };
            let expected =
                KernelTerm::written_conditional(args.clone().try_into().unwrap()).unwrap();
            assert_eq!(choice.rebuild(args.clone()), Some(expected));
            args[i] = KernelTerm::int32_literal(3);
            if choice.children()[i].ty() != args[i].ty() {
                assert!(choice.rebuild(args).is_none());
            }
        }
        let changed = choice
            .transform(|term, _| Ok((term == &guard).then(|| truth.clone())))
            .unwrap();
        assert_eq!(changed.ty(), &ty);
        assert_eq!(changed.children(), [truth.clone(), yes, no]);
        assert_eq!(
            choice
                .transform(|_, _| Ok(Some(KernelTerm::integer_literal(0.into()))))
                .err(),
            (ty != KernelType::Integer).then_some(WalkError::Invalid)
        );
    }
}

#[test]
fn shared_diamonds_use_a_worklist_and_preserve_unchanged_handles() {
    let _session = VerificationSession::enter();
    let x = variable(KernelType::Integer, 43);
    let mut term = x.clone();
    for _ in 0..4096 {
        term = pair(term);
    }
    let mut visits = 0;
    let copied = term
        .transform(|_, _| {
            visits += 1;
            Ok(None)
        })
        .unwrap();
    assert_eq!(copied.id(), term.id());
    assert_eq!(visits, 4097);
}

#[test]
fn an_unhandled_address_is_never_treated_as_a_closed_constant() {
    let _session = VerificationSession::enter();
    let pointer =
        crate::kernel::Pointer::new(Address::symbolic(Variable(41)), ProgramType::Int32Pointer);
    let term = KernelTerm::shared_pointer_value(pointer.shared().clone());
    assert_eq!(term.transform(|_, _| Ok(None)), Err(WalkError::Opaque));
    let result = term.transform(|t, _| Ok(t.pointer_payload().map(|_| t.clone())));
    assert_eq!(result.unwrap().id(), term.id());
}

#[test]
fn changed_machine_calls_retain_the_matching_producer() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let word = |id| variable(KernelType::Program(ProgramType::Int32), id);
    let integer = |id| variable(KernelType::Integer, id);
    let build = |x, y| {
        SharedPureApplication::intern_fixture(
            "mixed_producer".into(),
            vec![
                SharedMachineIntegerTerm::from_shared(format, word(x))
                    .unwrap()
                    .into(),
                PureFunctionArgument::Integer(SharedIntegerTerm::from_root(integer(y))),
            ],
        )
    };
    let original = build(10, 20);
    let root = KernelTermImport::click_call_root(format, &original);
    assert_eq!(
        root.rebuild(root.children().to_vec()).unwrap().id(),
        root.id()
    );
    let exports = crate::omt_census::conversion_count();
    for (x, y) in [(11, 20), (10, 21), (11, 21)] {
        let expected = build(x, y);
        let rebuilt = root.rebuild(vec![word(x), integer(y)]).unwrap();
        let new = rebuilt.captured_machine_application().unwrap();
        assert_eq!(new.name(), expected.name());
        assert_eq!(new.argument(0), expected.argument(0));
        assert_eq!(new.argument(1), expected.argument(1));
        assert_eq!(rebuilt.children(), [word(x), integer(y)]);
        assert_eq!(rebuilt.declared_result(), root.declared_result());
        assert!(!new.has_native_call_output());
    }
    assert!(root.rebuild(vec![integer(10), word(20)]).is_none());
    assert_eq!(
        root.captured_machine_application().unwrap().payload_id(),
        original.payload_id()
    );
    assert_eq!(crate::omt_census::conversion_count(), exports);
}

/// Form the expected result independently for each single-slot change.
fn check_slots<const N: usize>(
    types: [KernelType; N],
    form: impl Fn([KernelTerm; N]) -> KernelTerm,
) {
    let values = std::array::from_fn(|i| variable(types[i].clone(), 900 + i as u64));
    let root = form(values.clone());
    assert_eq!(root.children(), values);
    assert_eq!(root.rebuild(values.to_vec()).unwrap().id(), root.id());
    for i in 0..N {
        let mut expected = values.clone();
        expected[i] = variable(types[i].clone(), 990 + i as u64);
        let after = root.rebuild(expected.to_vec()).unwrap();
        assert_eq!(after, form(expected.clone()));
        assert_eq!(after.ty(), root.ty());
        for (position, child) in expected.iter().enumerate() {
            assert_eq!(after.children()[position].id(), child.id());
        }
        expected[i] = if types[i] == KernelType::Integer {
            KernelTerm::boolean_literal(true)
        } else {
            KernelTerm::integer_literal(1.into())
        };
        assert!(root.rebuild(expected.to_vec()).is_none());
    }
}

#[test]
fn all_numeric_slots_keep_the_operator_spelling_and_width() {
    let _session = VerificationSession::enter();
    let int = KernelType::Integer;
    let word = KernelType::Program(ProgramType::Int32);
    let float = KernelType::Program(ProgramType::Float32);
    let format = MachineIntegerType::Int32;
    let single = KernelFloatType::Float32;
    check_slots([int.clone(), int.clone()], |xs| {
        KernelTerm::integer_operation(KernelIntegerOperator::TruncatingQuotient, xs.into()).unwrap()
    });
    check_slots([int.clone(), int.clone()], |xs| {
        KernelTerm::integer_comparison(IntegerComparisonOperator::LessThan, xs).unwrap()
    });
    check_slots([int], |[x]| {
        KernelTerm::integer_to_machine(format, x).unwrap()
    });
    check_slots([KernelType::Bool], |[x]| {
        KernelTerm::bool_cast(format, x).unwrap()
    });
    check_slots([word.clone()], |[x]| {
        let machine = SharedMachineIntegerTerm::from_shared(format, x).unwrap();
        SharedIntegerTerm::from(IntegerTerm::Machine(machine))
            .root()
            .clone()
    });
    check_slots([word.clone()], |[x]| {
        KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            format,
            MachineIntegerType::UInt64,
            x,
        )
    });
    check_slots([word.clone()], |[x]| {
        KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, x)
    });
    check_slots([word.clone(), word.clone()], |xs| {
        KernelTerm::machine_binary_shared_as(
            MachineIntegerType::UInt32,
            format,
            MachineBinaryOp::Subtract,
            xs,
        )
    });
    check_slots([word.clone(), word.clone()], |xs| {
        KernelTerm::boolean_comparison(format, CompareRelation::LessThan, xs)
    });
    check_slots([word.clone(), word], |xs| {
        KernelTerm::boolean_overflow(format, OverflowOperation::Multiply, xs)
    });
    check_slots([float.clone()], |[x]| {
        KernelTerm::float_convert(KernelFloatType::Float64, ProgramType::Float32, x).unwrap()
    });
    check_slots([float.clone()], |[x]| {
        KernelTerm::float_negate(single, x).unwrap()
    });
    check_slots([float.clone()], |[x]| {
        KernelTerm::float_classify(single, FloatClassification::Nan, x).unwrap()
    });
    check_slots([float.clone(), float.clone()], |xs| {
        KernelTerm::float_binary(single, FloatBinaryOperator::Divide, xs).unwrap()
    });
    check_slots([float.clone(), float.clone()], |xs| {
        KernelTerm::float_compare(single, ComparisonOperator::Equal, xs).unwrap()
    });
    check_slots([float.clone(), float], |xs| {
        KernelTerm::float_identity(single, xs).unwrap()
    });
}

#[test]
fn constructor_match_and_fold_slots_keep_their_declarations() {
    let _session = VerificationSession::enter();
    let data = KernelMatch::test_scrutinee(vec![
        AlgebraicValueType::Program(ProgramType::Int32),
        AlgebraicValueType::Integer,
    ])
    .algebraic_type;
    let fields = [KernelType::Program(ProgramType::Int32), KernelType::Integer];
    check_slots(fields.clone(), |xs| {
        KernelConstructor::fixture(data.clone(), "Arm".into(), xs.into()).into_term()
    });
    check_slots(
        [KernelType::Algebraic(data.clone()), KernelType::Integer],
        |[root, body]| {
            KernelMatch::test_arm(
                root,
                vec![
                    variable(fields[0].clone(), 771),
                    variable(fields[1].clone(), 772),
                ],
                Default::default(),
                body,
            )
            .into_term()
        },
    );
    check_slots(std::array::from_fn(|_| KernelType::Integer), |args| {
        KernelFold::new(KernelFoldIndex::Integer, Variable(773), Variable(774), args)
            .unwrap()
            .into_term()
    });
    let ptr = KernelType::Program(ProgramType::Int32Pointer);
    check_slots([ptr], |[p]| {
        KernelTerm::shared_array_reference(None, p, ProgramType::Int32).unwrap()
    });
}

#[test]
fn interrupted_and_short_circuiting_consumers_restore_the_parent_scope() {
    struct Early {
        depth: usize,
        stop: bool,
    }
    impl Operation for Early {
        type Value = ();
        fn push_scope(&mut self, names: &[Declaration]) -> WalkResult<()> {
            assert_eq!(names.len(), 2);
            self.depth += 1;
            Ok(())
        }
        fn pop_scope(&mut self) {
            self.depth -= 1;
        }
        fn enter(&mut self, _: &KernelTerm, _: &BindingStack) -> WalkResult<Step<()>> {
            if self.depth < 2 {
                return Ok(Step::Descend);
            }
            if self.stop {
                Ok(Step::Break(()))
            } else {
                Err(WalkError::Work)
            }
        }
        fn finish(&mut self, _: &KernelTerm, _: &BindingStack, _: Vec<()>) -> WalkResult<()> {
            Ok(())
        }
    }
    let _session = VerificationSession::enter();
    let fold = |body| {
        KernelFold::new(
            KernelFoldIndex::Integer,
            Variable(11),
            Variable(12),
            [
                KernelTerm::integer_literal(0.into()),
                KernelTerm::integer_literal(2.into()),
                KernelTerm::integer_literal(0.into()),
                body,
            ],
        )
        .unwrap()
        .into_term()
    };
    let root = fold(fold(variable(KernelType::Integer, 11)));
    let mut consumer = Early {
        depth: 0,
        stop: false,
    };
    assert_eq!(root.fold_scoped(&mut consumer), Err(WalkError::Work));
    assert_eq!(consumer.depth, 0);
    consumer.stop = true;
    assert_eq!(root.fold_scoped(&mut consumer), Ok(()));
    assert_eq!(consumer.depth, 0);
}

#[test]
fn an_exhausted_wide_call_never_requests_the_next_adapter() {
    struct Limited {
        remaining: usize,
        requested: Vec<usize>,
    }
    impl Operation for Limited {
        type Value = ();
        fn checkpoint(&mut self, units: usize) -> WalkResult<()> {
            self.remaining = self.remaining.checked_sub(units).ok_or(WalkError::Work)?;
            Ok(())
        }
        fn enter(&mut self, _: &KernelTerm, _: &BindingStack) -> WalkResult<Step<()>> {
            Ok(Step::Descend)
        }
        fn input(&mut self, _: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<()>> {
            self.requested.push(slot.index);
            Ok(Some(()))
        }
        fn finish(&mut self, _: &KernelTerm, _: &BindingStack, _: Vec<()>) -> WalkResult<()> {
            panic!("an interrupted operation must not publish a partial result")
        }
    }
    let _session = VerificationSession::enter();
    let call = KernelTerm::fixture_call(
        KernelType::Bool,
        "wide".into(),
        vec![variable(KernelType::Integer, 42); 1024],
    );
    let mut limited = Limited {
        remaining: 3,
        requested: vec![],
    };
    assert_eq!(call.fold_scoped(&mut limited), Err(WalkError::Work));
    assert_eq!(limited.requested, [0, 1]);
}

#[test]
fn pointer_evidence_and_written_operands_change_together() {
    use crate::kernel::{Pointer, test_terms::scale_int32_root};
    let _session = VerificationSession::enter();
    let base = Pointer::new(Address::symbolic(Variable(440)), ProgramType::Int32Pointer);
    let index = variable(KernelType::Program(ProgramType::Int32), 441);
    let operands = [
        KernelTerm::shared_pointer_value(base.shared().clone()),
        index.clone(),
    ];
    let value = base.clone().with_address(Address::new(
        base.address().base.clone(),
        scale_int32_root(index, 4),
    ));
    let form = |p: &Pointer| {
        KernelTerm::shared_pointer_arithmetic(
            MachineBinaryOp::Add,
            4,
            operands.clone(),
            p.shared().clone(),
        )
    };
    let term = form(&value);
    assert_eq!(term.rebuild(operands.to_vec()).unwrap().id(), term.id());
    let mut changed = operands.to_vec();
    changed[1] = KernelTerm::int32_literal(1);
    assert!(
        term.rebuild(changed).is_none(),
        "a changed index needs a new complete value"
    );
    let refined = value
        .clone()
        .with_test_provenance(Address::symbolic(Variable(442)));
    assert_eq!(
        term.with_pointer_payload(refined.shared().clone()),
        form(&refined)
    );
    // A new address has no claim to the arithmetic that produced the old one.
    assert_eq!(
        term.with_pointer_payload(base.shared().clone()),
        operands[0]
    );
}
