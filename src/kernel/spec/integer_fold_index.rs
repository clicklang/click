//! Evaluated fold endpoints retain typed common roots. Native fold indices
//! remain explicit input/checking descriptors, rather than evaluator storage.
use super::*;

#[derive(Clone, Debug)]
pub(super) struct IntegerFoldIndexResult {
    pub(super) kind: KernelFoldIndex,
    pub(super) bounds: [KernelTerm; 2],
}

impl IntegerFoldIndexResult {
    /// `start < end` of an int32 range: some iteration runs.
    pub(super) fn int32_runs(&self) -> Proposition {
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        use crate::kernel::{CompareRelation, MachineOperandView::Shared};
        let [start, end] = &self.bounds;
        Proposition::condition_is(
            condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [Shared(start), Shared(end)],
            ),
            true,
        )
    }

    pub(super) fn item_domain(&self, item: Variable) -> (Sort, Proposition) {
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        use crate::kernel::{CompareRelation as R, MachineOperandView as V};
        let [start, end] = &self.bounds;
        match self.kind {
            KernelFoldIndex::Integer => {
                // StoredConditionTerm is still an explicit native proposition-output
                // boundary (10q); the retained endpoints themselves stay common.
                let mut output = KernelTermExport::default();
                let start = output.integer(start).expect("Integer fold start");
                let end = output.integer(end).expect("Integer fold end");
                let item = IntegerTerm::Variable(item);
                (
                    Sort::Integer,
                    Proposition::And(
                        Box::new(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::GreaterEqual
                                .condition(item.clone(), start.as_ref().clone()),
                            true,
                        )),
                        Box::new(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::LessThan
                                .condition(item, end.as_ref().clone()),
                            true,
                        )),
                    ),
                )
            }
            kind => {
                let format = if kind == KernelFoldIndex::Int32 {
                    MachineIntegerType::Int32
                } else {
                    MachineIntegerType::UInt64
                };
                let item = KernelTerm::variable(KernelType::Program(format.program_type()), item);
                let lower = if kind == KernelFoldIndex::Int32 {
                    condition_for_operand_views(
                        format,
                        R::GreaterEqual,
                        [V::Shared(&item), V::Shared(start)],
                    )
                } else {
                    condition_for_operand_views(
                        format,
                        R::LessEqual,
                        [V::Shared(start), V::Shared(&item)],
                    )
                };
                let upper = condition_for_operand_views(
                    format,
                    R::LessThan,
                    [V::Shared(&item), V::Shared(end)],
                );
                (
                    Sort::ProgramInteger(format),
                    Proposition::And(
                        Box::new(Proposition::condition_is(lower, true)),
                        Box::new(Proposition::condition_is(upper, true)),
                    ),
                )
            }
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        let [start, end] = &self.bounds;
        match self.kind {
            KernelFoldIndex::Integer => match (start.node(), end.node()) {
                (KernelTermNode::IntegerLiteral(a), KernelTermNode::IntegerLiteral(b)) => a >= b,
                _ => false,
            },
            KernelFoldIndex::Int32 => match (
                MachineOperandView::Shared(start).word32_constant(),
                MachineOperandView::Shared(end).word32_constant(),
            ) {
                (Some(a), Some(b)) => a as i32 >= b as i32,
                _ => false,
            },
            KernelFoldIndex::UInt64 => match (
                MachineOperandView::Shared(start).uint64_constant(),
                MachineOperandView::Shared(end).uint64_constant(),
            ) {
                (Some(a), Some(b)) => a >= b,
                _ => false,
            },
        }
    }
}

#[cfg(any(test, feature = "test-support"))]
impl From<IntegerRangeFoldIndex> for IntegerFoldIndexResult {
    fn from(value: IntegerRangeFoldIndex) -> Self {
        let (kind, start, end) =
            KernelFold::integer_index(&mut KernelTermImport::default(), &value);
        Self {
            kind,
            bounds: [start, end],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::VerificationSession;

    #[test]
    fn machine_fold_item_domain_keeps_the_declared_index_carrier() {
        use crate::kernel::CompareRelation as R;
        let _session = VerificationSession::enter();
        let [start, end, item] = [Variable(1011103), Variable(1011104), Variable(1011105)];
        for (kind, format, expected_sort, lower_relation, lower_variables) in [
            (
                KernelFoldIndex::Int32,
                MachineIntegerType::Int32,
                Sort::INT32,
                R::GreaterEqual,
                [item, start],
            ),
            (
                KernelFoldIndex::UInt64,
                MachineIntegerType::UInt64,
                Sort::ProgramInteger(MachineIntegerType::UInt64),
                R::LessEqual,
                [start, item],
            ),
        ] {
            let index = IntegerFoldIndexResult {
                kind,
                bounds: [start, end].map(|variable| KernelTerm::variable(kind.ty(), variable)),
            };
            let (sort, domain) = index.item_domain(item);
            assert_eq!(sort, expected_sort);
            let Proposition::And(lower, upper) = domain else {
                panic!("two item bounds");
            };
            for (bound, relation, variables) in [
                (lower, lower_relation, lower_variables),
                (upper, R::LessThan, [item, end]),
            ] {
                let Proposition::ConditionIs(condition, true) = *bound else {
                    panic!("asserted machine bound");
                };
                let (actual_format, actual_relation, operands) = condition
                    .producer_view()
                    .comparison()
                    .expect("machine comparison");
                assert_eq!((actual_format, actual_relation), (format, relation));
                assert_eq!(
                    operands.map(|word| word.variable().copied()),
                    variables.map(Some)
                );
            }
        }
    }

    #[test]
    fn retained_integer_binding_keeps_children_retained_and_restores_on_error() {
        let _session = VerificationSession::enter();
        let variable = Variable(1011100);
        let child: SharedIntegerTerm = IntegerTerm::Add(
            IntegerTerm::var(Variable(1011101)).into(),
            IntegerTerm::constant_i64(3).into(),
        )
        .into();
        let weak = child.downgrade();
        let source: SharedIntegerTerm = IntegerTerm::Multiply(child.clone(), child.clone()).into();
        drop(child);
        let root = KernelTermImport::default().integer(&source);
        let fields = [AlgebraicFieldResult::Shared(root.clone())];
        let mut execution_budget = ExecutionBudget::default();
        let mut evaluation = SpecEvaluation::logical(&mut execution_budget);
        let previous = IntegerResult::from(IntegerTerm::constant_i64(11));
        evaluation
            .integer_bindings
            .insert(variable, previous.clone());
        let result =
            evaluation.with_retained_integer_bindings(&[Some(variable)], &fields, |evaluation| {
                drop(source);
                assert!(
                    weak.upgrade()
                        .is_some_and(|root| !root.has_cached_native_argument()),
                    "a retained binding must not export native children"
                );
                assert_eq!(
                    evaluation
                        .bound_integer_term(&IntegerTerm::var(variable).into())?
                        .into_kernel(),
                    root
                );
                evaluation.with_integer_bindings(
                    &[Some(variable)],
                    &[AlgebraicValue::Integer(IntegerTerm::constant_i64(22))],
                    |evaluation| {
                        assert_eq!(
                            evaluation
                                .bound_integer_term(&IntegerTerm::var(variable).into())?
                                .as_const(),
                            Some(&22.into())
                        );
                        Err::<(), _>(ExecutionLimit::Paths)
                    },
                )
            });
        assert_eq!(result, Err(ExecutionLimit::Paths));
        assert_eq!(
            evaluation
                .bound_integer_term(&IntegerTerm::var(variable).into())
                .unwrap()
                .into_kernel(),
            previous.into_kernel()
        );
    }

    #[test]
    fn integer_fold_endpoint_handoff_keeps_the_bound_producer_root() {
        let _session = VerificationSession::enter();
        let variable = Variable(1011110);
        let root = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![
                KernelTerm::variable(KernelType::Integer, Variable(1011111)),
                KernelTerm::variable(KernelType::Integer, Variable(1011112)),
            ],
        )
        .unwrap();
        let index = SpecIntegerRangeFoldIndex::Integer {
            start: Box::new(SpecIntegerExpression::Term(
                IntegerTerm::var(variable).into(),
            )),
            end: Box::new(SpecIntegerExpression::Term(
                IntegerTerm::constant_i64(2).into(),
            )),
        };
        let mut execution_budget = ExecutionBudget::default();
        let mut evaluation = SpecEvaluation::logical(&mut execution_budget);
        evaluation
            .integer_bindings
            .insert(variable, IntegerResult::from_kernel(root.clone()));
        let paths = evaluate_spec_integer_range_fold_indices_in(
            SpecScope::unbound(&ExecutionState::new(), None),
            &index,
            &PureFactContext::new(),
            &mut evaluation,
        )
        .unwrap();
        let [(index, facts, obligations)] = paths.as_slice() else {
            panic!("one index path")
        };
        assert_eq!(index.kind, KernelFoldIndex::Integer);
        assert_eq!(index.bounds[0], root);
        assert!(facts.is_empty());
        assert!(obligations.is_empty());
        let fold = IntegerResult::range_fold(
            index.clone(),
            IntegerTerm::constant_i64(0).into(),
            Variable(1011113),
            Variable(1011114),
            IntegerTerm::var(Variable(1011113)).into(),
            Default::default(),
        )
        .into_kernel();
        assert_eq!(fold.children()[0], root);
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/integer_fold_index.rs");
}
