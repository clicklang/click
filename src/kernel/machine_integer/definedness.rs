//! Structural adapters between ordinary exact-result bounds and the private
//! overflow queries used by existing interval reasoning. Generated arithmetic
//! domains are ordinary propositions; these adapters never file an opaque
//! overflow fact or alter a lowered term.
//! A single bound identifies a candidate query, but only both bounds establish
//! representability. Unsigned overflow remains wrapping arithmetic.

use super::{FORMATS, Operation, comparison::ComparisonOperand, range, representation};
use crate::kernel::{
    IntegerComparisonOperator, IntegerTerm, KernelTerm, KernelTermNode, MachineIntegerType,
    MachineOperandView, Proposition, SharedIntegerTerm, StoredConditionTerm,
};

/// The formats whose definedness facts the kernel files, narrowest first:
/// those where C arithmetic's overflow is undefined behavior
/// (`representation::files_definedness`).
pub(crate) fn defined_formats() -> impl Iterator<Item = MachineIntegerType> {
    FORMATS
        .into_iter()
        .filter(|ty| representation::files_definedness(*ty))
}

/// The two Integer bounds a definedness fact is exactly equivalent to:
/// `defined(a + b)` on `int32` holds exactly when
/// `to_integer(a) + to_integer(b) <= 2147483647` and
/// `to_integer(a) + to_integer(b) >= -2147483648`, and likewise for `-`
/// and `*` and for every format with an overflow test. A refutation may
/// read the definedness fact as these bounds
/// ([`definedness_of_integer_bound`] checks a listed one).
pub(crate) fn integer_bounds_of_definedness(proposition: &Proposition) -> Vec<Proposition> {
    with_written_nonoverflow(proposition, bounds_for_operation)
        .into_iter()
        .flatten()
        .collect()
}

pub(in crate::kernel) fn bounds_for_operation(
    format: MachineIntegerType,
    operation: Operation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<[Proposition; 2]> {
    Some(ordinary_bounds(
        format,
        exact_result(format, operation, operands)?,
    ))
}

fn exact_result(
    format: MachineIntegerType,
    operation: Operation,
    [left, right]: [MachineOperandView<'_>; 2],
) -> Option<IntegerTerm> {
    Some(operation.exact(left.observe(format)?, right.observe(format)?))
}

pub(crate) fn ordinary_bounds(
    format: MachineIntegerType,
    exact: impl Into<SharedIntegerTerm>,
) -> [Proposition; 2] {
    let exact = exact.into();
    let range = range::format_range(format);
    [
        (IntegerComparisonOperator::LessEqual, &range.maximum_term),
        (IntegerComparisonOperator::GreaterEqual, &range.minimum_term),
    ]
    .map(|(operator, limit)| {
        let condition =
            StoredConditionTerm::integer_comparison(operator, exact.clone(), limit.clone());
        Proposition::condition_is(condition, true)
    })
}

/// The definedness fact whose Integer bound
/// ([`integer_bounds_of_definedness`]) is exactly `bound`, if any, at a
/// format whose definedness facts are filed ([`defined_formats`]). The
/// candidate is recomputed through the forward map, so only an exact
/// reading is accepted.
pub(crate) fn definedness_of_integer_bound(bound: &Proposition) -> Option<Proposition> {
    overflow_fact_of_integer_bound(bound, defined_formats())
}

/// The fact `not Overflows(F, op, a, b)`, for `F` among `formats`, whose
/// Integer bound ([`integer_bounds_of_definedness`]) is exactly `bound`,
/// if any: the converse of the equivalence, at any format.
pub(crate) fn overflow_fact_of_integer_bound(
    bound: &Proposition,
    formats: impl Iterator<Item = MachineIntegerType>,
) -> Option<Proposition> {
    let query = overflow_query_of_integer_bound(bound, formats)?;
    Some(Proposition::condition_is(query.stored_condition(), false))
}

/// Private query over the original operand handles. Ordinary bounds remain
/// the facts; materializing a legacy condition is a compatibility output only.
#[derive(Clone)]
pub(crate) struct OverflowQueryView {
    pub(crate) format: MachineIntegerType,
    pub(crate) operation: Operation,
    pub(crate) operands: [ComparisonOperand<'static>; 2],
    exact: SharedIntegerTerm,
}

impl OverflowQueryView {
    pub(crate) fn from_operands(
        format: MachineIntegerType,
        operation: Operation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<Self> {
        if !representation::has_overflow_test(format) {
            return None;
        }
        let exact = exact_result(format, operation, operands)?.into();
        Some(Self {
            format,
            operation,
            operands: operands.map(|operand| match operand {
                MachineOperandView::Old(term) => ComparisonOperand::Owned(term.clone()),
                MachineOperandView::Shared(_) => {
                    ComparisonOperand::Observation(operand.retain(format))
                }
            }),
            exact,
        })
    }
    pub(crate) fn operation_kind(&self) -> crate::kernel::OverflowOperation {
        self.operation.overflow_kind()
    }

    pub(crate) fn bounds(&self) -> [Proposition; 2] {
        ordinary_bounds(self.format, self.exact.clone())
    }

    /// The operation's operands as the machine predicates over them read
    /// them: a retained shared root, or the written word.
    pub(crate) fn operand_views(&self) -> [MachineOperandView<'_>; 2] {
        self.operands
            .each_ref()
            .map(ComparisonOperand::written_operand_view)
    }

    fn stored_condition(&self) -> StoredConditionTerm {
        StoredConditionTerm::written_overflow(
            self.format,
            self.operation_kind(),
            self.operand_views(),
        )
    }
}

pub(crate) fn overflow_query_of_integer_bound(
    bound: &Proposition,
    formats: impl Iterator<Item = MachineIntegerType>,
) -> Option<OverflowQueryView> {
    let (_, [first, second]) = written_bound(bound)?;
    // The operation and its operands are read from the bound's roots, never
    // through a native reading of the bound or its operands.
    let exact = if Operation::of_exact_root(first.root()).is_some() {
        first
    } else {
        second
    };
    let (operation, left, right) = Operation::of_exact_root(exact.root())?;
    let observes =
        |side: &KernelTerm| matches!(side.node(), KernelTermNode::MachineObservation { .. });
    if !observes(left) && !observes(right) {
        return None;
    }
    let carrier =
        |ty: MachineIntegerType, side: &KernelTerm| -> Option<ComparisonOperand<'static>> {
            match side.node() {
                KernelTermNode::MachineObservation { .. } => {
                    let machine = side.exact_shared_integer_observation()?;
                    let reads_side = |view: MachineOperandView<'_>| {
                        view.observe(ty).map(SharedIntegerTerm::from)
                            == Some(SharedIntegerTerm::from_root(side.clone()))
                    };
                    let view = machine.operand_view_preserving_casts();
                    if machine.ty().format().bits() == ty.format().bits() && reads_side(view) {
                        return Some(ComparisonOperand::Observation(view.retain(ty)));
                    }
                    let widened = machine.cast_operand(ty);
                    reads_side(widened.operand_view_preserving_casts())
                        .then_some(ComparisonOperand::Observation(widened))
                }
                KernelTermNode::IntegerLiteral(value) => ComparisonOperand::literal_at(ty, value),
                _ => None,
            }
        };
    formats
        .filter(|ty| representation::has_overflow_test(*ty))
        .find_map(|format| {
            let operands = [carrier(format, left)?, carrier(format, right)?];
            let query = OverflowQueryView {
                format,
                operation,
                operands,
                exact: exact.clone(),
            };
            query
                .bounds()
                .iter()
                .any(|expected| same_integer_bound(expected, bound))
                .then_some(query)
        })
}

fn written_bound(
    bound: &Proposition,
) -> Option<(IntegerComparisonOperator, [SharedIntegerTerm; 2])> {
    let Proposition::ConditionIs(condition, true) = bound else {
        return None;
    };
    let comparison = super::comparison::written_integer_comparison(condition.operand_view())?;
    matches!(
        comparison.0,
        IntegerComparisonOperator::LessEqual | IntegerComparisonOperator::GreaterEqual
    )
    .then_some(comparison)
}

/// Same-direction facts use their observation readings (rule W). Mirrored
/// bounds match the original operands in reverse order.
fn same_integer_bound(left: &Proposition, right: &Proposition) -> bool {
    let (Some((a, [x, y])), Some((b, [u, v]))) = (written_bound(left), written_bound(right)) else {
        return left
            .literal_condition()
            .is_some_and(|value| right.literal_condition() == Some(value));
    };
    if a == b {
        x.read_through_ref() == u.read_through_ref() && y.read_through_ref() == v.read_through_ref()
    } else {
        x == v && y == u
    }
}

/// Read one explicitly supplied ordinary range conjunction as an arithmetic
/// query. This is a structural adapter for existing interval certificates;
/// it neither adds an overflow fact nor searches the context for bounds.
pub(crate) fn ordinary_arithmetic_guard(proposition: &Proposition) -> Option<StoredConditionTerm> {
    Some(ordinary_arithmetic_guard_view(proposition)?.stored_condition())
}

pub(crate) fn ordinary_arithmetic_guard_view(
    proposition: &Proposition,
) -> Option<OverflowQueryView> {
    let Proposition::And(first, second) = proposition else {
        return None;
    };
    let query = overflow_query_of_integer_bound(first, defined_formats())?;
    let [upper, lower] = query.bounds();
    ((same_integer_bound(first, &upper) && same_integer_bound(second, &lower))
        || (same_integer_bound(first, &lower) && same_integer_bound(second, &upper)))
    .then_some(query)
}

/// Read a complete ordinary range domain or an explicitly written
/// nonoverflow condition, retaining the operand handles in either case.
pub(crate) fn range_domain_query(proposition: &Proposition) -> Option<OverflowQueryView> {
    ordinary_arithmetic_guard_view(proposition)
        .or_else(|| with_written_nonoverflow(proposition, OverflowQueryView::from_operands))
}

pub(in crate::kernel) fn with_written_nonoverflow<R>(
    proposition: &Proposition,
    read: impl FnOnce(MachineIntegerType, Operation, [MachineOperandView<'_>; 2]) -> Option<R>,
) -> Option<R> {
    let Proposition::ConditionIs(condition, false) = proposition else {
        return None;
    };
    let (format, operation, operands) =
        representation::overflow_operation(condition.producer_view())?;
    // Opaque operands retain their written producer or read scope. Some,
    // including conversions of opaque Integer arguments, cannot be retained
    // by the shared machine observation store.
    if operands.iter().any(|operand| {
        matches!(operand, MachineOperandView::Shared(root)
        if root.has_opaque_observation_boundary() || !root.is_shared_machine_operand())
    }) {
        let written = operands.map(MachineOperandView::written_predicate_operand);
        return read(
            format,
            operation,
            written
                .each_ref()
                .map(|operand| MachineOperandView::Old(operand.as_ref())),
        );
    }
    read(format, operation, operands)
}

/// Private input form for the existing interval proof rules. Stored facts,
/// obligations and certificate results keep the ordinary propositions. This
/// adapter reads only the explicit proposition, never the ambient context.
pub(crate) fn interval_query_form(proposition: &Proposition) -> Option<Proposition> {
    if let Some(condition) = ordinary_arithmetic_guard(proposition) {
        return Some(Proposition::condition_is(condition, false));
    }
    if let Proposition::And(left, right) = proposition {
        let a = interval_query_form(left);
        let b = interval_query_form(right);
        if a.is_some() || b.is_some() {
            return Some(Proposition::And(
                Box::new(a.unwrap_or_else(|| *left.clone())),
                Box::new(b.unwrap_or_else(|| *right.clone())),
            ));
        }
    }
    None
}

#[cfg(test)]
mod shared_query_tests {
    use super::*;
    use crate::kernel::OldMachineTerm;

    fn legacy_overflow_query(
        bound: &Proposition,
        formats: impl Iterator<Item = MachineIntegerType>,
    ) -> Option<Proposition> {
        let Some((
            crate::kernel::IntegerComparisonOperator::LessEqual
            | crate::kernel::IntegerComparisonOperator::GreaterEqual,
            ref operands,
            true,
        )) = bound.written_integer_comparison()
        else {
            return None;
        };
        // The comparison constructors may put the constant on either side.
        let [first, second] = operands;
        let exact = if Operation::of_exact(first).is_some() {
            first
        } else {
            second
        };
        let (_, left, right) = Operation::of_exact(exact)?;
        // An operand is an observation in the operation's format, or a
        // constant, which the forward map produces for a literal operand such
        // as `x + 1`. An `int32` observation of a narrow load or of a widened
        // narrow value reads as the narrow format's
        // (`IntegerTerm::from_machine`), so an operand's word is the one, as
        // written or widened, whose observation in the format gives the
        // operand back.
        let carrier = |ty: MachineIntegerType, side: &IntegerTerm| -> Option<OldMachineTerm> {
            match side {
                IntegerTerm::Machine(machine) => {
                    let word = machine.value().clone();
                    let widened = OldMachineTerm::Cast {
                        spelling: crate::kernel::MachineCastSpelling::Generic,
                        value: Box::new(word.clone()),
                        from: machine.ty(),
                        to: ty,
                    };
                    // A value of another width is never `ty`'s word as written:
                    // its word in `ty` is its widening, a node of its own.
                    let as_written =
                        (machine.ty().format().bits() == ty.format().bits()).then_some(word);
                    as_written.into_iter().chain([widened]).find(|word| {
                        IntegerTerm::from_machine(
                            ty,
                            crate::kernel::MachineOperandView::Old(&word.clone()),
                        )
                        .as_ref()
                            == Some(side)
                    })
                }
                IntegerTerm::Constant(value) => range::constant_word(ty, value),
                _ => None,
            }
        };
        if !matches!(left, IntegerTerm::Machine(_)) && !matches!(right, IntegerTerm::Machine(_)) {
            return None;
        }
        formats
            .filter_map(|ty| {
                let (a, b) = (carrier(ty, left)?, carrier(ty, right)?);
                Some(
                    Operation::ALL
                        .map(|operation| representation::overflow_condition(ty, operation, &a, &b)),
                )
            })
            .flatten()
            .flatten()
            .find_map(|condition| {
                let fact = Proposition::condition_is(condition, false);
                integer_bounds_of_definedness(&fact)
                    .iter()
                    .any(|expected| same_integer_bound(expected, bound))
                    .then_some(fact)
            })
    }

    #[test]
    fn shared_overflow_queries_preserve_the_legacy_reverse_map() {
        use crate::kernel::{MachineBinaryOp, Variable};
        let _session = crate::kernel::VerificationSession::enter();
        for format in FORMATS {
            let variable = OldMachineTerm::var(Variable(982201));
            let words = [
                variable.clone(),
                OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::Add,
                    variable.clone(),
                    variable.clone(),
                ),
                OldMachineTerm::Cast {
                    spelling: crate::kernel::MachineCastSpelling::Generic,
                    from: MachineIntegerType::Int32,
                    to: format,
                    value: Box::new(variable),
                },
            ];
            for word in words {
                let Some(observed) = IntegerTerm::from_machine(
                    format,
                    crate::kernel::MachineOperandView::Old(&word),
                ) else {
                    continue;
                };
                for operation in Operation::ALL {
                    let exact = operation.exact(observed.clone(), IntegerTerm::constant(1.into()));
                    for bounds_format in FORMATS {
                        let (min, max) = range::range(bounds_format);
                        for bound in [
                            Proposition::condition_is(
                                crate::kernel::IntegerComparisonOperator::LessEqual
                                    .condition(exact.clone(), IntegerTerm::constant(max)),
                                true,
                            ),
                            Proposition::condition_is(
                                crate::kernel::IntegerComparisonOperator::GreaterEqual
                                    .condition(exact.clone(), IntegerTerm::constant(min)),
                                true,
                            ),
                        ] {
                            assert_eq!(
                                overflow_fact_of_integer_bound(&bound, FORMATS.into_iter()),
                                legacy_overflow_query(&bound, FORMATS.into_iter()),
                                "{format:?} {operation:?}: {bound:?}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn explicit_shared_overflow_reads_match_written_bounds_without_exporting() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelTermImport, MachineBinaryOp, MachineCastSpelling,
            OverflowOperation, Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        for format in FORMATS {
            let variable = OldMachineTerm::var(Variable(982204));
            let words = [
                variable.clone(),
                OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::Add,
                    variable.clone(),
                    variable.clone(),
                ),
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: MachineIntegerType::Int32,
                    to: format,
                    value: Box::new(variable),
                },
            ];
            for word in words {
                for op in [
                    OverflowOperation::Add,
                    OverflowOperation::Subtract,
                    OverflowOperation::Multiply,
                    OverflowOperation::Divide,
                    OverflowOperation::ShiftLeft,
                ] {
                    let one = range::constant_word(format, &1.into()).unwrap();
                    let operands = [&word, &one];
                    let mut import = KernelTermImport::for_exact_field_inputs();
                    let root = KernelTerm::boolean_overflow_raw(
                        format,
                        op,
                        operands.map(|operand| import.machine(format, operand)),
                    );
                    let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
                    for polarity in [true, false] {
                        let actual = Proposition::condition_is(stored.clone(), polarity);
                        let before = KernelTermExport::machine_export_count();
                        let bounds = integer_bounds_of_definedness(&actual);
                        let query = range_domain_query(&actual);
                        assert_eq!(KernelTermExport::machine_export_count(), before);
                        assert!(!root.has_cached_native_argument());

                        let expected = Operation::from_overflow(op).filter(|_| !polarity).and_then(
                            |operation| {
                                let [left, right] = operands
                                    .map(|word| MachineOperandView::Old(word).observe(format));
                                Some(operation.exact(left?, right?))
                            },
                        );
                        let expected_bounds: Vec<_> = expected
                            .clone()
                            .map(|exact| ordinary_bounds(format, exact))
                            .into_iter()
                            .flatten()
                            .collect();
                        assert_eq!(bounds, expected_bounds, "{format:?} {op:?} {word:?}");
                        assert_eq!(
                            query.map(|q| q.exact),
                            expected.map(SharedIntegerTerm::from)
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn overflow_outputs_preserve_each_integer_address_class() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::{
            Address, AddressObjectClass, KernelTerm, KernelTermImport, OverflowOperation, Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let classes = [CScalarClass::Int, CScalarClass::Char];
        let outputs = classes.map(|class| {
            let address = OldMachineTerm::IntegerAddress(
                Box::new(Address::symbolic(Variable(982205))),
                AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
            );
            let mut import = KernelTermImport::for_exact_field_inputs();
            let left = import.machine(format, &address);
            assert!(left.has_opaque_observation_boundary() || !left.is_shared_machine_operand());
            let root = KernelTerm::boolean_overflow_raw(
                format,
                OverflowOperation::Add,
                [
                    left,
                    import.machine(format, &OldMachineTerm::uint64_constant(1)),
                ],
            );
            let source = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                false,
            );

            range_domain_query(&source).unwrap().stored_condition()
        });
        assert_eq!(outputs[0], outputs[1]);
        for (output, class) in outputs.iter().zip(classes) {
            let (_, _, [left, _]) = output.operand_view().overflow().unwrap();
            let written = left.written_predicate_operand();
            let OldMachineTerm::IntegerAddress(_, annotation) = written.as_ref() else {
                unreachable!()
            };
            assert_eq!(annotation.class(), Some(CAccessClass::Scalar(class)));
        }
    }

    #[test]
    fn overflow_literals_and_cached_producers_keep_typed_predicates() {
        use crate::kernel::{KernelTerm, KernelTermExport, KernelType, Variable};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(3_137_445),
        );
        let exact = Operation::Add.exact(
            MachineOperandView::Shared(&variable)
                .observe(format)
                .unwrap(),
            IntegerTerm::constant(1.into()),
        );
        let [upper, _] = ordinary_bounds(format, exact);
        let query = overflow_query_of_integer_bound(&upper, std::iter::once(format)).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let [left, right] = query.operand_views();
        assert!(matches!(left, MachineOperandView::Shared(root) if root == &variable));
        assert!(matches!(right, MachineOperandView::Shared(root)
            if root == &KernelTerm::machine_word(format, 1)));
        let cold = query.stored_condition();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for operand in &query.operands {
            operand.boxed_value();
        }
        let exports = KernelTermExport::machine_export_count();
        assert!(
            query
                .operand_views()
                .iter()
                .all(|view| matches!(view, MachineOperandView::Shared(_)))
        );
        assert_eq!(query.stored_condition(), cold);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn arithmetic_queries_keep_the_written_conversion_operand() {
        use super::super::identity::{
            IntegerOperationRangeBound, explicit_mathematical, mathematical,
        };
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelType, MachineOperandView, SharedMachineIntegerTerm,
            Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(989_805);
        for root in [
            KernelTerm::integer_to_machine(
                format,
                KernelTerm::variable(KernelType::Integer, variable),
            )
            .unwrap(),
            KernelTerm::bool_cast(format, KernelTerm::variable(KernelType::Bool, variable))
                .unwrap(),
        ] {
            let observed = IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
            );
            let exports = KernelTermExport::machine_export_count();
            assert!(explicit_mathematical(&observed).is_none());
            assert!(mathematical(&observed).is_none());

            let bound = IntegerOperationRangeBound {
                exact: Operation::Add
                    .exact(observed.clone(), IntegerTerm::constant(2.into()))
                    .into(),
                bound: i32::MAX.into(),
                lower: false,
            };
            let query = bound.overflow_query().expect("an addition range query");
            let condition = query.stored_condition();
            let (_, _, [left, _]) = condition.producer_view().overflow().unwrap();
            assert!(matches!(left, MachineOperandView::Shared(term) if term == &root));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_machine_leaf());

            let legacy = IntegerTerm::from_machine(
                format,
                crate::kernel::MachineOperandView::Old(&KernelTermExport::machine(&root).unwrap()),
            )
            .unwrap();
            assert_eq!(mathematical(&observed), mathematical(&legacy));
            let legacy_bound = IntegerOperationRangeBound {
                exact: Operation::Add
                    .exact(legacy, IntegerTerm::constant(2.into()))
                    .into(),
                ..bound
            };
            assert_eq!(
                condition,
                legacy_bound.overflow_query().unwrap().stored_condition(),
            );
        }
    }

    mod scaling_tests {
        include!("../../scaling_tests/kernel/machine_integer/definedness/tests.rs");
    }
}
