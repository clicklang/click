//! Bounded retained Boolean value rewriting on the active substitution scope.
//! Scalar predicate leaves and native whole-condition lookup modes are admitted
//! separately; an unsupported common guard is never exported as a fallback.
use super::*;
use std::cell::RefCell;

impl TermRewrite<'_> {
    pub(super) fn rewrite_boolean_variable(&mut self, variable: Variable) -> StoredConditionTerm {
        let field = StoredConditionTerm::variable(variable);
        if !self.begin_stored_condition_visit(&field) {
            return StoredConditionTerm::constant(false);
        }
        if renaming() && !self.source_disabled && !self.scope.program_values.contains_key(&variable)
        {
            let target = match self.bitvector {
                Some((source, to)) if matches!(source.node(), KernelTermNode::Variable(v) if *v == variable) => {
                    if let KernelTermNode::Variable(v) = to.node() {
                        Some(*v)
                    } else {
                        None
                    }
                }
                _ => self.typed_variables.as_ref().and_then(|m| {
                    match m.program_values.get(&variable)? {
                        TypedProgramValueReplacement::Variable(v) => Some(*v),
                        _ => None,
                    }
                }),
            };
            if let Some(v) = target {
                self.changed = true;
                return StoredConditionTerm::variable(v);
            }
        }
        let replacement = self
            .typed_variables
            .as_ref()
            .and_then(|replacements| replacements.program_values.get(&variable));
        if !self.scope.program_values.contains_key(&variable)
            && let Some(condition) =
                replacement.and_then(TypedProgramValueReplacement::bool_cast_condition)
        {
            self.changed = true;
            return condition;
        }
        if let Some(value) = self.cited_logical_value(&field) {
            return StoredConditionTerm::constant(value);
        }
        if let Some((from, to)) = self.condition_exact
            && field.producer_view().syntax_equal(from)
        {
            self.changed = true;
            return to.stored_field();
        }
        if let Some(collected) = &mut self.collected_conditions {
            collected.push(field.clone());
        }
        if let Some(mapped) = self.scope.program_values.get(&variable) {
            return StoredConditionTerm::variable(*mapped);
        }
        if let Some(truth) = replacement.and_then(TypedProgramValueReplacement::bool_truth) {
            self.changed = true;
            return truth;
        }
        field
    }

    pub(super) fn rewrite_boolean_literal(
        &mut self,
        field: &StoredConditionTerm,
    ) -> StoredConditionTerm {
        if !self.begin_stored_condition_visit(field) {
            return StoredConditionTerm::constant(false);
        }
        if let Some(value) = self.cited_logical_value(field) {
            return StoredConditionTerm::constant(value);
        }
        if let Some((from, to)) = self.condition_exact
            && field.producer_view().syntax_equal(from)
        {
            self.changed = true;
            return to.stored_field();
        }
        field.clone()
    }

    pub(in crate::kernel::proof) fn rewrite_boolean_field(
        &mut self,
        field: &StoredConditionTerm,
    ) -> Option<StoredConditionTerm> {
        let exact = self.condition_exact;
        let view = field.producer_view();
        if view.constant().is_some() {
            return Some(self.rewrite_boolean_literal(field));
        }
        if let Some(variable) = view.variable() {
            return Some(self.rewrite_boolean_variable(*variable));
        }
        let traverse = view.is_bool_value_form();
        if !traverse && exact.is_none() && self.algebraic.is_none() {
            return None;
        }
        if view.call_name().is_some() {
            return self.rewrite_stored_boolean_call(field);
        }
        // Pointer substitution has its own ordered, written operand comparison.
        // An exact replacement at any other leaf can retain the producer of
        // the replacement even when the subject itself has native spelling.
        if !traverse
            && (field.pointer_equality().is_some()
                || exact.is_none_or(|(_, to)| !to.is_bool_value_form()))
        {
            return None;
        }
        if !self.source_variables_reserved {
            let mut variables = self.new_carrier_variables();
            collect_stored_condition_carriers(field, &mut variables);
            self.reserve_source_variables(variables);
        }
        if let Some((from, to)) = exact
            && view.syntax_equal(from)
        {
            if !self.begin_stored_condition_visit(field) {
                return Some(StoredConditionTerm::constant(false));
            }
            self.changed = true;
            return Some(to.stored_field());
        }
        if !traverse {
            return None;
        }
        let root = field.root()?;
        let rewrite = RefCell::new(self);
        let result = root.map_boolean_with_connectives_cached(
            |term| {
                let mut rewrite = rewrite.borrow_mut();
                let view = BooleanOperandView::Shared(term);
                if matches!(
                    term.node(),
                    KernelTermNode::If { .. } | KernelTermNode::BoolEqual { .. }
                ) && (rewrite.logical_conditions.is_some() || rewrite.cited_conditions.is_some())
                    && let Some(value) = rewrite.cited_logical_value(&view.stored_field())
                {
                    if !rewrite.begin_condition_visit() {
                        return Some(KernelTerm::boolean_literal(false));
                    }
                    return Some(KernelTerm::boolean_literal(value));
                }
                let (from, to) = exact?;
                if term == root || !view.syntax_equal(from) {
                    return None;
                }
                if !rewrite.begin_condition_visit() {
                    return Some(KernelTerm::boolean_literal(false));
                }
                rewrite.changed = true;
                Some(to.stored_field().kernel_operand())
            },
            |leaf| {
                let mut rewrite = rewrite.borrow_mut();
                if matches!(leaf.node(), KernelTermNode::BoolLiteral(_)) {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return Ok(rewrite.rewrite_boolean_literal(&field).kernel_operand());
                }
                if let KernelTermNode::Variable(variable) = leaf.node() {
                    return Ok(rewrite.rewrite_boolean_variable(*variable).kernel_operand());
                }
                if let KernelTermNode::Call { .. } = leaf.node() {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return rewrite
                        .rewrite_stored_boolean_call(&field)
                        .map(|result| result.kernel_operand())
                        .ok_or(());
                }
                if matches!(leaf.node(), KernelTermNode::IntegerCompare { .. }) {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return rewrite
                        .rewrite_stored_integer_comparison(&field)
                        .map(|result| result.kernel_operand())
                        .ok_or(());
                }
                if matches!(leaf.node(), KernelTermNode::BoolCompare { .. }) {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return rewrite
                        .rewrite_stored_machine_comparison(&field)
                        .map(|result| result.kernel_operand())
                        .ok_or(());
                }
                if let Some(rewritten) = rewrite
                    .rewrite_float_predicate(BooleanOperandView::Shared(leaf))
                    .or_else(|| {
                        rewrite.rewrite_algebraic_equality(BooleanOperandView::Shared(leaf))
                    })
                {
                    return Ok(rewritten.kernel_operand());
                }
                if let Some(rewritten) =
                    rewrite.rewrite_stored_overflow(BooleanOperandView::Shared(leaf))
                {
                    return Ok(rewritten.kernel_operand());
                }
                let rewritten = rewrite.condition(&BooleanOperandView::Shared(leaf).stored_field());
                Ok(KernelTermImport::for_exact_field_inputs().stored_condition(&rewritten))
            },
            |term, children| {
                let mut rewrite = rewrite.borrow_mut();
                if !rewrite.begin_condition_visit() {
                    return Err(());
                }
                if let Some(collected) = &mut rewrite.collected_conditions {
                    collected.extend(
                        term.children()
                            .iter()
                            .map(BooleanOperandView::Shared)
                            .filter(|view| view.constant().is_none() && !view.is_bool_value_form())
                            .map(BooleanOperandView::stored_field),
                    );
                }
                let raw = rewrite.integer_exact.is_some();
                let result = match (term.node(), children) {
                    (KernelTermNode::If { .. }, [guard, yes, no]) if raw => {
                        KernelTerm::boolean_if_raw([guard.clone(), yes.clone(), no.clone()])
                    }
                    (KernelTermNode::BoolEqual { .. }, [left, right]) if raw => {
                        KernelTerm::boolean_equal_raw([left.clone(), right.clone()])
                    }
                    (KernelTermNode::If { arguments }, [guard, yes, no]) => {
                        let guard = common_boolean::folded_shared_machine_condition(guard.clone());
                        let selected = (guard != arguments[0])
                            .then(|| StoredConditionTerm::from_root(guard.clone()))
                            .flatten()
                            .as_ref()
                            .and_then(crate::kernel::spec::logical_spec_if_arm);
                        match selected {
                            Some(true) => yes.clone(),
                            Some(false) => no.clone(),
                            None => KernelTerm::boolean_if([guard, yes.clone(), no.clone()]),
                        }
                    }
                    (KernelTermNode::BoolEqual { .. }, [left, right]) => {
                        KernelTerm::boolean_equal([left.clone(), right.clone()])
                    }
                    _ => return Err(()),
                };
                if (rewrite.logical_conditions.is_some()
                    || rewrite.cited_conditions.is_some()
                    || rewrite.conditions.is_some_and(|facts| !facts.is_empty()))
                    && result != *term
                    && let Some(value) = rewrite
                        .cited_logical_value(&BooleanOperandView::Shared(&result).stored_field())
                {
                    return Ok(KernelTerm::boolean_literal(value));
                }
                Ok(result)
            },
        );
        match result {
            Ok(result) => StoredConditionTerm::from_root(result),
            Err(()) if rewrite.borrow().checked_work_exhausted() => {
                Some(StoredConditionTerm::constant(false))
            }
            Err(()) => None,
        }
    }

    pub(in crate::kernel) fn shared_boolean_operand(
        &mut self,
        root: &KernelTerm,
    ) -> Option<KernelTerm> {
        if root.ty() != &KernelType::Bool {
            return None;
        }
        if matches!(
            root.node(),
            KernelTermNode::If { .. } | KernelTermNode::BoolEqual { .. }
        ) && (self.condition_exact.is_some()
            || self.conditions.is_some()
            || self.cited_conditions.is_some()
            || self.collected_conditions.is_some())
        {
            // Native lookup precedes descent, including at internal guards.
            // Its retained dispatch must be implemented before admitting it.
            return None;
        }
        self.reserve_shared_rewrite_variables_once(root)?;
        if self.checked_work_exhausted() {
            return None;
        }
        // Both callbacks share this exact active scope. The traversal's local
        // node memo retains common connectives and avoids unfolding DAGs.
        let (memo, frame) = self.rewrite_memo();
        let key = |term: &KernelTerm| (term.id(), frame, RewritePolicy::Ordinary);
        let reuse = self.integer_exact.is_none()
            && self.condition_exact.is_none()
            && self.conditions.is_none()
            && self.cited_conditions.is_none()
            && self.collected_conditions.is_none();
        let rewrite = RefCell::new(self);
        root.map_boolean_with_connectives_cached(
            |term| {
                reuse
                    .then(|| memo.borrow().get(&key(term)).cloned())
                    .flatten()
            },
            |term| {
                let result = rewrite
                    .borrow_mut()
                    .shared_boolean_scalar_leaf(term)
                    .ok_or(())?;
                memo.borrow_mut().insert(key(term), result.clone());
                Ok(result)
            },
            |term, children| {
                let mut rewrite = rewrite.borrow_mut();
                rewrite.visit();
                if rewrite.checked_work_exhausted() {
                    return Err(());
                }
                let raw = rewrite.integer_exact.is_some();
                let result = match (term.node(), children) {
                    (KernelTermNode::If { .. }, [guard, yes, no]) => {
                        let guard = if raw {
                            guard.clone()
                        } else {
                            common_boolean::folded_shared_machine_condition(guard.clone())
                        };
                        let arguments = [guard, yes.clone(), no.clone()];
                        Ok(if raw {
                            KernelTerm::boolean_if_raw(arguments)
                        } else {
                            KernelTerm::boolean_if(arguments)
                        })
                    }
                    (KernelTermNode::BoolEqual { .. }, [left, right]) => {
                        let arguments = [left.clone(), right.clone()];
                        Ok(if raw {
                            KernelTerm::boolean_equal_raw(arguments)
                        } else {
                            KernelTerm::boolean_equal(arguments)
                        })
                    }
                    _ => Err(()),
                }?;
                memo.borrow_mut().insert(key(term), result.clone());
                Ok(result)
            },
        )
        .ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cited_machine_conditional_retains_its_written_guard_root() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        use crate::kernel::test_terms::{int32_if, int32_literal, int32_variable};
        let [left, right] = [992183, 992184].map(int32_variable);
        let overflow = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [&left, &right].map(MachineOperandView::Shared),
        );
        let comparison = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::GreaterEqual,
            [&right, &left].map(MachineOperandView::Shared),
        );
        for field in [overflow, comparison] {
            let root = field.root().expect("stored predicate");
            assert_eq!(
                crate::kernel::StoredConditionTerm::from_root(root.clone())
                    .unwrap()
                    .root(),
                Some(root)
            );
            let word = int32_if(&field, int32_literal(1), int32_literal(2));
            for (truth, result) in [(true, 1), (false, 2)] {
                let conditions = HashMap::from([(field.clone(), truth)]);
                assert_eq!(
                    TermRewrite::for_decided_guards(&HashMap::new(), &conditions)
                        .shared_machine_operand(&word),
                    Some(int32_literal(result))
                );
            }
        }
    }

    #[test]
    fn stored_float_rewrites_use_exact_operands_and_citations() {
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            use crate::kernel::test_terms::{int32_literal, int32_variable, machine_literal};
            let (carrier, nan_bits, zero_bits) = match format {
                KernelFloatType::Float32 => (MachineIntegerType::UInt32, 0x7fc0_1234, 0x8000_0000),
                KernelFloatType::Float64 => (
                    MachineIntegerType::UInt64,
                    0x7ff8_0000_0000_1234,
                    0x8000_0000_0000_0000,
                ),
            };
            let [nan, other_nan, zero] = [nan_bits, nan_bits + 1, zero_bits]
                .map(|bits| format.written_literal(carrier, bits));
            let subject =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(992188));
            let subject_root = int32_variable(992188);
            let zero_replacement = machine_literal(carrier, zero_bits);
            let compare = |left: &KernelTerm, right: &KernelTerm| {
                KernelTerm::float_compare(
                    format,
                    ComparisonOperator::LessThan,
                    [left.clone(), right.clone()],
                )
                .unwrap()
            };
            let classify = |value: &KernelTerm| {
                KernelTerm::float_classify(format, FloatClassification::Nan, value.clone()).unwrap()
            };
            for (root, expected, other) in [
                (
                    compare(&nan, &subject),
                    compare(&nan, &zero),
                    compare(&other_nan, &subject),
                ),
                (classify(&subject), classify(&zero), classify(&other_nan)),
            ] {
                let field = StoredConditionTerm::from_root(root.clone()).unwrap();
                let wrong = StoredConditionTerm::from_root(other).unwrap();
                for exported in [false, true] {
                    let field = if exported {
                        let restored = KernelTermExport::stored_condition(&root).unwrap();
                        for child in root.children() {
                            KernelTermExport::float(child).unwrap();
                        }
                        restored
                    } else {
                        field.clone()
                    };
                    let mut rewrite =
                        TermRewrite::for_bits_checked(&subject_root, &zero_replacement);
                    let claim = Proposition::condition_is(field.clone(), false);
                    let Proposition::ConditionIs(result, false) =
                        rewrite.rewrite_proposition(&claim)
                    else {
                        panic!("expected a false predicate");
                    };
                    assert!(rewrite.changed);
                    assert_eq!(rewrite.refusal(), None);
                    assert_eq!(result.root(), Some(&expected));
                    let word =
                        KernelTerm::bool_cast(MachineIntegerType::Int32, field.kernel_operand())
                            .unwrap();
                    let inputs = HashMap::new();
                    for cited in [&field, &wrong] {
                        let facts = HashMap::from([(cited.clone(), false)]);
                        let mut replay = TermRewrite::for_decided_guards(&inputs, &facts);
                        let actual = replay.shared_machine_operand(&word).unwrap();
                        assert_eq!(replay.refusal(), None);
                        if cited == &field {
                            assert_eq!(actual, int32_literal(0));
                        } else {
                            assert_eq!(actual, word);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn float_guard_replay_requires_the_cited_predicate() {
        use crate::kernel::proof::{PureFactStore, fact_reasoning::normalize_using_conditions};
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable =
                |id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id));
            let comparison = |op| {
                KernelTerm::float_compare(format, op, [variable(992184), variable(992185)]).unwrap()
            };
            let classification =
                |kind| KernelTerm::float_classify(format, kind, variable(992184)).unwrap();
            for (source, different) in [
                (
                    comparison(ComparisonOperator::LessThan),
                    comparison(ComparisonOperator::GreaterEqual),
                ),
                (
                    classification(FloatClassification::Nan),
                    classification(FloatClassification::Zero),
                ),
            ] {
                let guard = StoredConditionTerm::from_root(source).unwrap();
                let premise = Proposition::condition_is(guard.clone(), false);
                let other = Proposition::condition_is(
                    StoredConditionTerm::from_root(different).unwrap(),
                    true,
                );
                let goal = Proposition::condition_is(
                    crate::kernel::test_terms::conditions::int32_equal(
                        KernelTerm::bool_cast(MachineIntegerType::Int32, guard.kernel_operand())
                            .unwrap(),
                        crate::kernel::test_terms::int32_literal(0),
                    ),
                    true,
                );
                let facts = PureFactStore::from_ordered(&[premise.clone(), other.clone()]);
                assert!(
                    normalize_using_conditions(&goal, std::slice::from_ref(&premise), &facts)
                        .is_ok()
                );
                assert!(normalize_using_conditions(&goal, &[other], &facts).is_err());
                assert!(
                    normalize_using_conditions(&goal, &[premise], &PureFactStore::default())
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn retained_overflow_rewrites_use_only_cited_guard_truth() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let operands = [992180, 992181].map(crate::kernel::test_terms::int32_variable);
        let field = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            operands.each_ref().map(MachineOperandView::Shared),
        );
        let root = field.root().expect("stored overflow");
        let nested = StoredConditionTerm::boolean_if_raw(
            field.clone(),
            StoredConditionTerm::constant(true),
            StoredConditionTerm::constant(false),
        );
        let cast_format = MachineIntegerType::UInt16;
        let cast = KernelTerm::bool_cast(cast_format, root.clone()).unwrap();
        for truth in [true, false] {
            let conditions = HashMap::from([(field.clone(), truth)]);
            let replacement = StoredConditionTerm::constant(!truth);
            let native = HashMap::new();
            let mut direct = TermRewrite::for_decided_guards(&native, &conditions);
            direct.condition_exact = Some((field.producer_view(), replacement.producer_view()));
            assert_eq!(
                direct
                    .rewrite_written_field(&field)
                    .producer_view()
                    .constant(),
                Some(truth)
            );
            let nested = TermRewrite::for_decided_guards(&HashMap::new(), &conditions)
                .rewrite_boolean_field(&nested)
                .expect("retained conditional result");
            assert_eq!(nested.producer_view().constant(), Some(truth));
            let expected = KernelTerm::machine_word(cast_format, u128::from(truth));
            assert_eq!(
                TermRewrite::for_decided_guards(&HashMap::new(), &conditions)
                    .shared_machine_operand(&cast),
                Some(expected)
            );
        }
        let ambient = PureFactContext::new().assume_condition_field(field.clone(), false);
        let conditions = HashMap::new();
        let result = TermRewrite::for_conditions_with_graph(&conditions, &ambient.equality_graph)
            .rewrite_written_field(&field);
        assert!(result.producer_view().syntax_equal(field.producer_view()));
    }

    #[test]
    fn retained_overflow_read_replacement_keeps_the_raw_predicate() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        use crate::kernel::test_terms::{int32_literal, int32_read, stored, view};
        let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
        let address = Address::symbolic(Variable(992182));
        let read = int32_read(point.clone(), address.clone());
        let one = int32_literal(1);
        let field = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Subtract,
            [view(&read), view(&one)],
        );
        let premise = Proposition::condition_is(field, false);
        let source = super::super::ComparisonReadSource::read_at(point, &address, LoadKind::Int32);
        let rewritten =
            TermRewrite::comparison_read_batch(&premise, [(source, stored(int32_literal(2)))]);
        // Replacing the read leaves the raw subtraction predicate, even
        // though both operands are now literals.
        let expected = StoredConditionTerm::from_root(KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Subtract,
            [int32_literal(2), one],
        ))
        .unwrap();
        assert_eq!(rewritten, Some(Proposition::condition_is(expected, false)));
    }

    #[test]
    fn overflow_read_batch_keeps_written_operand_order_and_sibling_selection() {
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let points = [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ];
        let addresses = [992183, 992185].map(|id| Address::symbolic(Variable(id)));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(992184));
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let kind = LoadKind::of_type(format.program_type()).unwrap();
            let reads: [KernelTerm; 2] = std::array::from_fn(|index| {
                KernelTerm::scalar_read_descriptor(format, &points[index], &addresses[index], kind)
                    .unwrap()
            });
            let bits = 1 << (format.bits() - 1);
            let replacement = crate::kernel::test_terms::stored(
                crate::kernel::test_terms::machine_literal(format, bits),
            );
            for selected in [0, 1] {
                let sibling = 1 - selected;
                let source = super::super::ComparisonReadSource::read_at(
                    points[selected].clone(),
                    &addresses[selected],
                    kind,
                );
                for choice in [false, true] {
                    let mut operands = reads.clone();
                    if choice {
                        operands[selected] = KernelTerm::machine_if_shared(
                            format,
                            [guard.clone(), reads[0].clone(), reads[1].clone()],
                        );
                    }
                    let field = StoredConditionTerm::written_overflow(
                        format,
                        OverflowOperation::Subtract,
                        operands.each_ref().map(MachineOperandView::Shared),
                    );
                    let input = Proposition::condition_is(field, false);
                    let exports = KernelTermExport::machine_export_count();
                    let result = TermRewrite::comparison_read_batch(
                        &input,
                        [(source.clone(), replacement.clone())],
                    )
                    .expect("overflow read replay");
                    let Proposition::ConditionIs(result, false) = result else {
                        panic!("expected the written overflow predicate");
                    };
                    let (actual_format, operation, slots) =
                        result.producer_view().overflow().unwrap();
                    assert_eq!(
                        (actual_format, operation),
                        (format, OverflowOperation::Subtract)
                    );
                    let expected_sibling = MachineOperandView::Shared(&reads[sibling]);
                    let replaced = if choice {
                        let (actual_guard, arms) = slots[selected].conditional_view().unwrap();
                        assert!(actual_guard.syntax_equal(BooleanOperandView::Shared(&guard)));
                        assert!(arms[sibling].same_written_cell(expected_sibling));
                        arms[selected]
                    } else {
                        slots[selected]
                    };
                    assert_eq!(replaced.written_literal_bits(), Some((format, bits)));
                    assert!(slots[sibling].same_written_cell(expected_sibling));
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    fn cases() -> Vec<StoredConditionTerm> {
        let a = crate::kernel::StoredConditionTerm::variable(Variable(992100));
        let b = crate::kernel::StoredConditionTerm::variable(Variable(992101));
        let leaves = [
            StoredConditionTerm::constant(false),
            StoredConditionTerm::constant(true),
            a,
            b,
        ];
        let mut cases = leaves.to_vec();
        for left in &leaves {
            for right in &leaves {
                for guard in &leaves {
                    cases.push(crate::kernel::StoredConditionTerm::boolean_if_raw(
                        guard.clone(),
                        left.clone(),
                        right.clone(),
                    ));
                }
            }
        }
        cases.push(crate::kernel::StoredConditionTerm::boolean_if_raw(
            cases[12].clone(),
            cases[29].clone(),
            cases[41].clone(),
        ));
        cases
    }

    // The fixture grammar is limited to literals, variables and conditionals.
    // Apply substitution to each atom independently to check the DAG visitor.
    fn expected_substitution(
        rewrite: &mut TermRewrite<'_>,
        operand: BooleanOperandView<'_>,
    ) -> KernelTerm {
        if let Some(children) = operand.conditional() {
            return KernelTerm::boolean_if(
                children.map(|child| expected_substitution(rewrite, child)),
            );
        }
        if let Some(value) = operand.constant() {
            rewrite
                .rewrite_boolean_literal(&StoredConditionTerm::constant(value))
                .kernel_operand()
        } else {
            rewrite
                .rewrite_boolean_variable(*operand.variable().expect("fixture variable"))
                .kernel_operand()
        }
    }

    #[test]
    fn retained_boolean_values_preserve_native_substitution_and_active_scope() {
        let _session = VerificationSession::enter();
        let from = Variable(992100);
        for replacement in [
            crate::kernel::proof::term_rewrite::machine_literal_root(MachineIntegerType::UInt8, 0),
            crate::kernel::proof::term_rewrite::machine_literal_root(MachineIntegerType::UInt8, 1),
            crate::kernel::proof::term_rewrite::bool_cast_root(
                &crate::kernel::StoredConditionTerm::variable(Variable(992102)),
            ),
        ] {
            let program = BTreeMap::from([(from, TypedProgramValueReplacement::Root(replacement))]);
            let integer = BTreeMap::new();
            let algebraic = BTreeMap::new();
            for a in [
                crate::kernel::StoredConditionTerm::variable(from),
                StoredConditionTerm::constant(false),
            ] {
                for b in [
                    crate::kernel::StoredConditionTerm::variable(Variable(992101)),
                    StoredConditionTerm::constant(true),
                ] {
                    let root = StoredConditionTerm::boolean_equal_raw(a.clone(), b.clone())
                        .kernel_operand();
                    for scoped in [false, true] {
                        let mut baseline =
                            TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                        let mut rewrite =
                            TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                        if scoped {
                            baseline.push_program_substitution_scope(from, Variable(992103));
                            rewrite.push_program_substitution_scope(from, Variable(992103));
                        }
                        let expected =
                            KernelTerm::boolean_equal([&a, &b].map(|atom| {
                                expected_substitution(&mut baseline, atom.operand_view())
                            }));
                        assert_eq!(rewrite.shared_boolean_operand(&root), Some(expected));
                    }
                    let from = IntegerTerm::Variable(Variable(992110)).into();
                    let to = IntegerTerm::constant_i64(9).into();
                    assert_eq!(
                        TermRewrite::for_integer_exact(&from, &to).shared_boolean_operand(&root),
                        Some(root.clone())
                    );
                }
            }
            for input in cases() {
                for scoped in [false, true] {
                    let root = input.kernel_operand();
                    let mut baseline =
                        TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                    let mut rewrite =
                        TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                    let native_scope = scoped
                        .then(|| baseline.push_program_substitution_scope(from, Variable(992103)));
                    let root_scope = scoped
                        .then(|| rewrite.push_program_substitution_scope(from, Variable(992103)));
                    let expected = expected_substitution(&mut baseline, input.operand_view());
                    // Literal roots are process-wide. An earlier compatibility read
                    // may already have supplied their Boolean argument.
                    let was_cached_literal = |term: &KernelTerm| {
                        matches!(term.node(), KernelTermNode::BoolLiteral(_))
                            && term.has_cached_native_argument()
                    };
                    let input_cached = was_cached_literal(&root);
                    let output_cached = was_cached_literal(&expected);
                    let exports = KernelTermExport::machine_export_count();
                    let actual = rewrite
                        .shared_boolean_operand(&root)
                        .expect("supported Boolean value");
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(root.has_cached_native_argument(), input_cached);
                    assert_eq!(actual.has_cached_native_argument(), output_cached);
                    assert_eq!(rewrite.refusal_status(), baseline.refusal_status());
                    assert_eq!(rewrite.changed, baseline.changed);
                    assert_eq!(actual, expected, "input={input:?}, scoped={scoped}");
                    if let Some(scope) = root_scope {
                        rewrite.pop_program_substitution_scope(scope);
                    }
                    if let Some(scope) = native_scope {
                        baseline.pop_program_substitution_scope(scope);
                    }
                }
            }
        }
    }

    #[test]
    fn retained_boolean_exact_integer_mode_keeps_raw_connectives() {
        let _session = VerificationSession::enter();
        let from = IntegerTerm::Variable(Variable(992110)).into();
        let to = IntegerTerm::constant_i64(9).into();
        for input in cases() {
            let root = input.kernel_operand();
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let exports = KernelTermExport::machine_export_count();
            let actual = rewrite.shared_boolean_operand(&root).unwrap();
            assert_eq!(actual.id(), root.id());
            assert!(!actual.has_cached_native_argument());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(rewrite.refusal_status().is_none());
        }
    }

    #[test]
    fn retained_boolean_checked_collection_preserves_work_refusal() {
        let _session = VerificationSession::enter();
        let mut input = StoredConditionTerm::variable(Variable(992130));
        for index in 0..32 {
            input = crate::kernel::StoredConditionTerm::boolean_equal_raw(
                input,
                crate::kernel::StoredConditionTerm::variable(Variable(992131 + index)),
            );
        }
        let root = input.kernel_operand();
        let from = IntegerTerm::Variable(Variable(992170)).into();
        let to = IntegerTerm::constant_i64(9).into();
        let (result, refusal, visits) = crate::instrumentation::with_run_work_limit(4, || {
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let result = rewrite.shared_boolean_operand(&root);
            (result, rewrite.refusal(), rewrite.visits)
        });
        assert!(result.is_none());
        assert_eq!(refusal, Some(RewriteRefusal::WorkExhausted));
        assert_eq!(
            visits, 0,
            "exhausted source collection must stop before rewriting"
        );
        let goal = Proposition::condition_is(input, true);
        crate::instrumentation::with_run_work_limit(4, || {
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let _ = rewrite.rewrite_proposition(&goal);
            assert_eq!(rewrite.refusal(), Some(RewriteRefusal::WorkExhausted));
        });
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_boolean_atom_collection_is_replayed_on_cached_reads() {
        let _session = VerificationSession::enter();
        let input = crate::kernel::StoredConditionTerm::variable(Variable(992180));
        let root = input.kernel_operand();
        let mut baseline = TermRewrite::empty();
        baseline.collected_conditions = Some(Vec::new());
        let mut rewrite = TermRewrite::empty();
        rewrite.collected_conditions = Some(Vec::new());
        for _ in 0..2 {
            baseline.rewrite_boolean_field(&input).unwrap();
            rewrite.shared_boolean_operand(&root).unwrap();
        }
        assert_eq!(rewrite.collected_conditions, baseline.collected_conditions);
        assert_eq!(rewrite.collected_conditions.as_ref().unwrap().len(), 2);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_boolean_nonadmission_preserves_lookup_and_leaf_boundaries() {
        let _session = VerificationSession::enter();
        let from = crate::kernel::StoredConditionTerm::variable(Variable(992120));
        let to = crate::kernel::StoredConditionTerm::constant(true);
        let input =
            crate::kernel::StoredConditionTerm::boolean_equal_raw(from.clone(), from.clone());
        let root = input.kernel_operand();
        let mut exact =
            TermRewrite::for_condition_operands(from.producer_view(), to.producer_view());
        assert!(exact.shared_boolean_operand(&root).is_none());
        assert!(exact.refusal_status().is_none());
        let cited = HashMap::from([(from.clone(), true)]);
        let native = HashMap::new();
        let mut facts = TermRewrite::for_decided_guards(&native, &cited);
        assert!(facts.shared_boolean_operand(&root).is_none());
        assert!(facts.refusal_status().is_none());
        // Atomic exact lookup still goes through the native selected leaf.
        let atom = from.kernel_operand();
        let mut exact =
            TermRewrite::for_condition_operands(from.producer_view(), to.producer_view());
        let output = exact.shared_boolean_operand(&atom).unwrap();
        assert!(matches!(output.node(), KernelTermNode::BoolLiteral(true)));
        assert!(exact.refusal_status().is_none());
        // Truth-word replacement preserves the native produced scalar value;
        // it is not recursively substituted or folded as an ordinary input.
        let integer = BTreeMap::new();
        let algebraic = BTreeMap::new();
        for replacement in [
            TypedProgramValueReplacement::Root(
                crate::kernel::proof::term_rewrite::machine_literal_root(
                    MachineIntegerType::Int32,
                    0,
                ),
            ),
            TypedProgramValueReplacement::Root(
                crate::kernel::proof::term_rewrite::machine_literal_root(
                    MachineIntegerType::Int32,
                    1,
                ),
            ),
            TypedProgramValueReplacement::Variable(Variable(992121)),
        ] {
            let program = BTreeMap::from([(Variable(992120), replacement)]);
            let mut baseline = TermRewrite::for_typed_variables(&program, &integer, &algebraic);
            let expected = baseline.rewrite_boolean_field(&from).unwrap();
            assert!(
                expected.operand_view().constant().is_none()
                    && expected.operand_view().variable().is_none(),
                "the non-UInt8 truth-word path requires scalar/compound leaf support"
            );
            let mut rewrite = TermRewrite::for_typed_variables(&program, &integer, &algebraic);
            let exports = KernelTermExport::machine_export_count();
            let actual = rewrite.shared_boolean_operand(&atom).unwrap();
            assert_eq!(rewrite.refusal_status(), baseline.refusal_status());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!atom.has_cached_native_argument());
            let expected_root = expected.kernel_operand();
            assert_eq!(actual, expected_root);
            assert_eq!(
                actual.condition_storage_key(),
                expected_root.condition_storage_key()
            );
        }
        let read = crate::kernel::StoredConditionTerm::boolean_cell_read(
            ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
            Address::symbolic(Variable(992122)),
        )
        .kernel_operand();
        let mut rewrite = TermRewrite::empty();
        assert_eq!(rewrite.shared_boolean_operand(&read), Some(read.clone()));
        assert!(rewrite.refusal_status().is_none());
        assert!(!root.has_cached_native_argument());
        assert!(!read.has_cached_native_argument());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_boolean.rs");
}
