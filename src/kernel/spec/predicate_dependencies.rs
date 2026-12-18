use super::*;

/// Check the resource-model dependency claim on a registered definition.
/// Opaque pure calls depend on their explicit arguments; memory is captured by
/// predicate memory arguments. This walk borrows the definition and is linear
/// in its written body, without consulting unrelated definitions or proof facts.
pub(in crate::kernel) fn observes_resource_state(proposition: &SpecProposition) -> bool {
    use super::walk::{SpecNode, Visit, WalkBudget, Walked, walk_spec};
    let walked = walk_spec(
        SpecNode::Proposition(proposition),
        WalkBudget::Deadline,
        |node| match node {
            SpecNode::Proposition(
                SpecProposition::Predicate {
                    resource_state_dependent: true,
                    ..
                }
                | SpecProposition::MutexHeld(_)
                | SpecProposition::ResourceSeparate { .. }
                | SpecProposition::ResourceViewable { .. }
                | SpecProposition::ResourceContains { .. },
            )
            | SpecNode::Expression(
                SpecExpression::CountedResourceCount { .. } | SpecExpression::ResourceField { .. },
            )
            | SpecNode::Integer(SpecIntegerExpression::ResourceField(_)) => Visit::Stop(()),
            SpecNode::Algebraic(algebraic)
                if matches!(
                    algebraic.node,
                    SpecAlgebraicExpressionNode::ResourceField(_)
                ) =>
            {
                Visit::Stop(())
            }
            _ => Visit::Descend,
        },
    );
    // An incomplete walk cannot certify independence from the model.
    !matches!(walked, Walked::Completed)
}

/// Whether a predicate application quotes the population state it is
/// evaluated at: its hidden state argument is that state's
/// [`ExecutionState::resource_state_source`]. A function-contract fact is
/// independent of the population and keeps the canonical empty state.
pub(in crate::kernel) fn predicate_quotes_population_state(
    name: &str,
    resource_state_dependent: bool,
) -> bool {
    resource_state_dependent && FunctionContract::surface_name_from_predicate(name).is_none()
}

/// Whether a registered predicate identity (a [`PredicateUnfolding`]'s
/// predicate, a `Predicate` node) quotes the population state it is lowered
/// at. Reads only that node.
pub(in crate::kernel) fn identity_quotes_population_state(predicate: &SpecProposition) -> bool {
    matches!(
        predicate,
        SpecProposition::Predicate { name, resource_state_dependent, .. }
            if predicate_quotes_population_state(name, *resource_state_dependent)
    )
}

/// Whether lowering `proposition` builds a predicate that quotes the
/// population state ([`predicate_quotes_population_state`]). Computed once
/// when a contract interface's ensures are set; a call reads the mark.
pub(in crate::kernel) fn quotes_population_state(proposition: &SpecProposition) -> bool {
    use super::walk::{SpecNode, Visit, WalkBudget, Walked, walk_spec};
    let walked = walk_spec(
        SpecNode::Proposition(proposition),
        WalkBudget::Deadline,
        |node| match node {
            SpecNode::Proposition(SpecProposition::Predicate {
                name,
                resource_state_dependent,
                ..
            }) if predicate_quotes_population_state(name, *resource_state_dependent) => {
                Visit::Stop(())
            }
            _ => Visit::Descend,
        },
    );
    // An incomplete walk cannot show the ensure is independent of the
    // population state.
    !matches!(walked, Walked::Completed)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn literal() -> SpecExpression {
        SpecExpression::value(crate::kernel::test_terms::int32_literal_value(0))
    }

    fn count() -> SpecExpression {
        SpecExpression::CountedResourceCount {
            name: "member".into(),
            arguments: vec![],
        }
    }

    fn predicate(dependent: bool) -> SpecProposition {
        SpecProposition::Predicate {
            name: "wrapper".into(),
            arguments: vec![],
            resource_state_dependent: dependent,
            resource_snapshot: None,
        }
    }

    #[test]
    fn registered_predicate_cannot_hide_count_dependency() {
        let nested = SpecProposition::ExistsInt32 {
            name: "witness".into(),
            variable: Variable(0),
            body: Box::new(SpecProposition::Not(Box::new(SpecProposition::Defined(
                count(),
            )))),
        };
        for body in [
            nested,
            predicate(true),
            SpecProposition::MutexHeld(Box::new(literal())),
        ] {
            let registered =
                PredicateUnfolding::new(predicate(false), body, PredicateClause::Ensure(0));
            assert!(matches!(
                registered.predicate(),
                SpecProposition::Predicate {
                    resource_state_dependent: true,
                    resource_snapshot: None,
                    ..
                }
            ));
        }
    }

    #[test]
    fn opaque_pure_calls_observe_only_explicit_resource_arguments() {
        for (argument, expected) in [(literal(), false), (count(), true)] {
            let body = SpecProposition::Defined(SpecExpression::PureFunctionApplication {
                call: crate::kernel::SpecPureCall::fixture(
                    "identity".into(),
                    crate::kernel::KernelType::Program(ProgramType::Int32),
                    vec![SpecPureFunctionArgument::Value(argument)],
                ),
                pointer_result: None,
                result_object_class: None,
            });
            assert_eq!(observes_resource_state(&body), expected);
        }
        let sequence = SpecProposition::SequenceMembership {
            element: literal(),
            sequence: SpecSequenceExpression::Literal(vec![count()]),
        };
        assert!(observes_resource_state(&sequence));
        let integer = SpecProposition::IntegerComparison {
            left: SpecIntegerExpression::FromMachine(Box::new(count())),
            operator: IntegerComparisonOperator::Equal,
            right: SpecIntegerExpression::Term(IntegerTerm::constant(0.into()).into()),
        };
        assert!(observes_resource_state(&integer));
    }

    #[test]
    fn truncation_operands_preserve_predicate_resource_dependencies() {
        for remainder in [false, true] {
            for count_on_left in [false, true] {
                for dependent in [false, true] {
                    let observed = SpecIntegerExpression::FromMachine(Box::new(if dependent {
                        count()
                    } else {
                        literal()
                    }));
                    let constant = SpecIntegerExpression::Term(IntegerTerm::constant_i64(3).into());
                    let (left, right) = if count_on_left {
                        (observed, constant)
                    } else {
                        (constant, observed)
                    };
                    let expression = if remainder {
                        SpecIntegerExpression::TruncatingRemainder(Box::new(left), Box::new(right))
                    } else {
                        SpecIntegerExpression::TruncatingQuotient(Box::new(left), Box::new(right))
                    };
                    let body = SpecProposition::IntegerComparison {
                        left: expression,
                        operator: IntegerComparisonOperator::Equal,
                        right: SpecIntegerExpression::Term(IntegerTerm::constant_i64(0).into()),
                    };
                    let registered =
                        PredicateUnfolding::new(predicate(false), body, PredicateClause::Ensure(0));
                    assert!(
                        matches!(registered.predicate(), SpecProposition::Predicate {
                        resource_state_dependent, ..
                    } if *resource_state_dependent == dependent)
                    );
                }
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/spec/predicate_dependencies/tests.rs");
    }
}
