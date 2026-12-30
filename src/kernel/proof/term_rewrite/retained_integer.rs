//! Integer rewrites use one iterative walk. The operand projection can
//! decline an unsupported guard without committing a result. Fields and
//! general rewrites also enter scopes and retain the original producer
//! of a machine observation.
use super::operands::ArmChoice;
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Head, Operation, Slot, Step, Visits, WalkError, WalkResult,
};

impl TermRewrite<'_> {
    pub(super) fn reserve_shared_rewrite_variables_once(
        &mut self,
        root: &KernelTerm,
    ) -> Option<()> {
        if !self.source_variables_reserved {
            let mut variables = self.new_carrier_variables();
            let mut supported = true;
            let mut seen = BTreeSet::new();
            visit_carriers(root, &mut variables, |term, variables| {
                variables.note_node();
                let layer = term.node().layer();
                match layer.head {
                    _ if term.ty().machine_integer_type().is_some() => {
                        collect_machine_operand_carriers(term, variables);
                    }
                    Head::Variable(variable) => {
                        if term.ty() == &KernelType::Integer {
                            variables.integer.insert(variable);
                        }
                    }
                    Head::Atom => {}
                    Head::If
                        if term.ty() == &KernelType::Integer
                            && self.collected_conditions.is_some() =>
                    {
                        // Producing written guard candidates still belongs to
                        // the condition collector.
                        supported = false;
                        return Ok(Step::Break(()));
                    }
                    Head::If | Head::BoolEqual | Head::Integer(_) | Head::IntegerCompare(_) => {
                        return Ok(Step::Descend);
                    }
                    Head::BoolCompare(..) | Head::BoolOverflow(..) | Head::Observe(_) => {
                        for child in layer.children {
                            collect_machine_operand_carriers(child, variables);
                            if variables.exhausted() {
                                break;
                            }
                        }
                    }
                    Head::Fold(fold) if term.ty() == &KernelType::Integer => {
                        variables.integer.insert(fold.accumulator);
                        if fold.index == KernelFoldIndex::Integer {
                            variables.integer.insert(fold.item);
                        } else {
                            variables.program_values.insert(fold.item);
                        }
                        return Ok(Step::Descend);
                    }
                    Head::Call(_) if term.ty() == &KernelType::Integer => {
                        collect_typed_operand_carriers_seen(layer.children, variables, &mut seen);
                    }
                    _ => {
                        supported = false;
                        return Ok(Step::Break(()));
                    }
                }
                Ok(Step::Done(()))
            });
            if !supported && !variables.exhausted() {
                return None;
            }
            self.reserve_source_variables(variables);
            if self.checked_work_exhausted() {
                return None;
            }
        }
        Some(())
    }

    pub(in crate::kernel) fn shared_integer_operand(
        &mut self,
        root: &KernelTerm,
    ) -> Option<KernelTerm> {
        self.shared_integer_operand_in(root, RewritePolicy::IntegerOperand)
    }

    pub(in crate::kernel) fn retained_integer_field(
        &mut self,
        root: &KernelTerm,
    ) -> Option<KernelTerm> {
        self.reserve_shared_rewrite_variables_once(root)?;
        self.shared_fold_integer_child(root)
    }

    /// The enclosing scope has already reserved its carriers.
    pub(super) fn shared_fold_integer_child(&mut self, root: &KernelTerm) -> Option<KernelTerm> {
        let retain = MATCH_REDUCTION_SUSPENDED.with(std::cell::Cell::get);
        self.shared_integer_operand_in(root, RewritePolicy::for_match(retain))
    }

    pub(super) fn can_rewrite_exact_observation(&self, root: &KernelTerm) -> bool {
        root.is_integer_observation_arithmetic()
            && self.integer_exact.is_some_and(|(source, replacement)| {
                source.mathematical_root().is_none()
                    && source
                        .root()
                        .exact_shared_integer_observation()
                        .is_some_and(|value| value.shared_operand().is_some())
                    && (replacement.mathematical_root().is_some()
                        || replacement
                            .root()
                            .exact_shared_integer_observation()
                            .is_some_and(|value| value.shared_operand().is_some()))
            })
    }

    /// Rule W matches an occurrence up to its observation's value
    /// reading. The replacement is terminal, even beneath a binder.
    pub(super) fn integer_replacement_at(&mut self, term: &KernelTerm) -> Option<KernelTerm> {
        let (source, replacement) = self.integer_exact?;
        if self.source_disabled || self.integer_shadowed {
            return None;
        }
        // Rule W reads through the operands of an Integer operation, keeping
        // its operator. A machine observation reads as another observation
        // or a literal. Comparing their full identities would walk both the
        // written and read-through DAGs before we visit the children.
        if matches!(term.node(), KernelTermNode::IntegerOperation { .. })
            && matches!(
                source.root().node(),
                KernelTermNode::MachineObservation { .. }
            )
        {
            return None;
        }
        let input = SharedIntegerTerm::from_operand(term)?;
        if &input != source && input.read_through_ref() != source.read_through_ref() {
            return None;
        }
        self.charge_rewrite_work(
            replacement
                .as_constant()
                .map_or(1, |v| v.bits() as usize + 1),
        );
        self.changed = true;
        Some(replacement.root().clone())
    }

    pub(super) fn shared_integer_operand_in(
        &mut self,
        root: &KernelTerm,
        policy: RewritePolicy,
    ) -> Option<KernelTerm> {
        if root.ty() != &KernelType::Integer {
            return None;
        }
        let partial = policy == RewritePolicy::IntegerOperand;
        if partial {
            if self.integer_exact.is_some() {
                return None;
            }
            self.reserve_shared_rewrite_variables_once(root)?;
            self.visit();
        }
        if self.checked_work_exhausted() {
            return None;
        }
        let (memo, frame) = self.rewrite_memo();
        root.fold_scoped(&mut IntegerRewrite {
            rewrite: self,
            root: root.id(),
            policy,
            memo,
            frame,
            choices: Vec::new(),
        })
        .ok()
    }

    /// Arithmetic and conditionals use the ordinary scheduler. Other
    /// inputs have their own rules for scopes, observations or replay.
    fn integer_input(
        &mut self,
        term: &KernelTerm,
        partial: bool,
        retain: bool,
    ) -> Option<KernelTerm> {
        Some(match term.node() {
            KernelTermNode::IntegerLiteral(value) => {
                if self.integer_variables.is_some()
                    || self.typed_variables.is_some()
                    || self.enforce_integer_work_limit
                {
                    self.charge_rewrite_work(value.bits() as usize + 1);
                    if self.checked_work_exhausted() {
                        return None;
                    }
                }
                term.clone()
            }
            KernelTermNode::Variable(variable) => {
                let rewritten = self.rewrite_integer_variable(*variable);
                if self.checked_work_exhausted() {
                    return None;
                }
                if matches!(rewritten, IntegerTerm::Variable(result) if result == *variable) {
                    term.clone()
                } else {
                    SharedIntegerTerm::from(rewritten).into_root()
                }
            }
            KernelTermNode::Fold(fold) if !partial => self.retained_fold_in(fold).ok()?.into_term(),
            KernelTermNode::Match(matched) if !partial => {
                self.rewrite_retained_match_value_in(matched, retain)?
            }
            KernelTermNode::MachineObservation { .. } if !partial => {
                let original = term.exact_shared_integer_observation()?;
                let observed = self.integer_observation(&original).ok()?;
                if matches!(&observed, IntegerTerm::Machine(machine) if machine.producer() == original.producer())
                {
                    term.clone()
                } else {
                    SharedIntegerTerm::from(observed).into_root()
                }
            }
            KernelTermNode::MachineObservation { format, operand } => {
                let rewritten = self.shared_machine_operand(operand)?;
                let changed = rewritten != *operand;
                let observed = self.rewritten_observation(*format, &rewritten, changed);
                if !changed && matches!(observed, IntegerTerm::Machine(_)) {
                    // A no-op keeps the producer's exact observation handle.
                    term.clone()
                } else {
                    SharedIntegerTerm::from(observed).into_root()
                }
            }
            KernelTermNode::Call { .. } if !partial => {
                // A written producer owns any exact slot envelopes.
                // A typed call can also take a conditional pointer,
                // which has no single descriptor to put in a native call.
                if let Some(application) = term.captured_machine_application() {
                    let output = self.rewrite_application(application)?;
                    if output.payload_id() == application.payload_id() {
                        term.clone()
                    } else {
                        SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(output))
                            .into_root()
                    }
                } else {
                    self.rewrite_operand(term)?
                }
            }
            _ => return None,
        })
    }
}

struct IntegerRewrite<'r, 'a> {
    rewrite: &'r mut TermRewrite<'a>,
    root: u64,
    policy: RewritePolicy,
    frame: RewriteFrame,
    memo: RewriteMemo,
    choices: Vec<ArmChoice>,
}

impl IntegerRewrite<'_, '_> {
    fn partial(&self) -> bool {
        self.policy == RewritePolicy::IntegerOperand
    }

    fn policy_at(&self, term: &KernelTerm) -> RewritePolicy {
        if self.partial() {
            return self.policy;
        }
        let retain = matches!(term.node(), KernelTermNode::Match(_))
            && if term.id() == self.root {
                self.policy == RewritePolicy::RetainMatch
            } else {
                self.frame.suspend_reduction
            };
        RewritePolicy::for_match(retain)
    }

    fn remember(&self, term: &KernelTerm, value: KernelTerm) -> WalkResult<KernelTerm> {
        if self.rewrite.refusal_status().is_some() {
            return Err(WalkError::Opaque);
        }
        let key = (term.id(), self.frame, self.policy_at(term));
        self.memo.borrow_mut().insert(key, value.clone());
        Ok(value)
    }
}

impl Operation for IntegerRewrite<'_, '_> {
    type Value = KernelTerm;

    fn visits(&self) -> Visits {
        // The rewrite owns a scope-aware memo across multiple roots,
        // so it can also reuse work across operands of a comparison.
        Visits::Occurrences
    }

    fn checkpoint(&mut self, units: usize) -> WalkResult<()> {
        self.rewrite.charge_rewrite_work(units);
        if self.rewrite.checked_work_exhausted() {
            Err(WalkError::Work)
        } else {
            Ok(())
        }
    }

    fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<KernelTerm>> {
        let policy = self.policy_at(term);
        let key = (term.id(), self.frame, policy);
        if let Some(value) = self.memo.borrow().get(&key).cloned() {
            return Ok(Step::Done(value));
        }
        self.rewrite.visit();
        if self.rewrite.checked_work_exhausted() {
            return Err(WalkError::Work);
        }
        let value = if let Some(value) = self.rewrite.integer_replacement_at(term) {
            value
        } else if matches!(term.node().layer().head, Head::Integer(_) | Head::If) {
            return Ok(Step::Descend);
        } else {
            self.rewrite
                .integer_input(term, self.partial(), policy == RewritePolicy::RetainMatch)
                .ok_or(WalkError::Opaque)?
        };
        self.remember(term, value).map(Step::Done)
    }

    fn input(&mut self, parent: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<KernelTerm>> {
        if !matches!(parent.node().layer().head, Head::If) {
            return Ok(None);
        }
        let partial = self.partial();
        self.rewrite
            .conditional_input(slot, &mut self.choices, partial)
    }

    fn finish(
        &mut self,
        term: &KernelTerm,
        _: &BindingStack,
        mut inputs: Vec<KernelTerm>,
    ) -> WalkResult<KernelTerm> {
        if matches!(term.node().layer().head, Head::If) {
            let choice = self.choices.pop().ok_or(WalkError::Invalid)?;
            if let Some(selected) = choice.selected {
                return self.remember(term, inputs.swap_remove(selected));
            }
            if !choice.keep_equal {
                let (yes, no) = (&inputs[1], &inputs[2]);
                let same = if self.partial() {
                    yes.integer_native_syntax_equal(no)
                } else {
                    yes == no
                        || SharedIntegerTerm::from_operand(yes).ok_or(WalkError::Invalid)?
                            == SharedIntegerTerm::from_operand(no).ok_or(WalkError::Invalid)?
                };
                if same {
                    return self.remember(term, inputs.swap_remove(1));
                }
            }
        }
        self.remember(term, term.rebuild(inputs).ok_or(WalkError::Invalid)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;

    fn native(operator: KernelIntegerOperator, children: &[IntegerTerm]) -> IntegerTerm {
        let a = children[0].clone().into();
        if operator == KernelIntegerOperator::Negate {
            return IntegerTerm::Negate(a);
        }
        let b = children[1].clone().into();
        match operator {
            KernelIntegerOperator::Add => IntegerTerm::Add(a, b),
            KernelIntegerOperator::Subtract => IntegerTerm::Subtract(a, b),
            KernelIntegerOperator::Multiply => IntegerTerm::Multiply(a, b),
            KernelIntegerOperator::TruncatingQuotient => IntegerTerm::TruncatingQuotient(a, b),
            KernelIntegerOperator::TruncatingRemainder => IntegerTerm::TruncatingRemainder(a, b),
            KernelIntegerOperator::Negate => unreachable!(),
        }
    }

    #[test]
    fn exact_observation_rewrite_preserves_historical_reads() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let address = Address::symbolic(Variable(992842));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        let observe = |point| {
            let operand = roots::read_root(format, point, address.clone(), LoadKind::Int32);
            let value: SharedIntegerTerm = IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(format, operand).unwrap(),
            )
            .into();
            let root = KernelTermImport::default().integer(&value);
            (value, root)
        };
        let (source, before) = observe(ProgramPoint::at(&before));
        let (_, after) = observe(ProgramPoint::at(&after));
        let stored = |root| Term::Integer(StoredIntegerTerm::from_root(root).unwrap());
        let goal = Proposition::Equal(stored(before.clone()), stored(after.clone()));
        let replacement: SharedIntegerTerm = IntegerTerm::constant_i64(21).into();
        let mut rewrite = TermRewrite::for_integer_exact(&source, &replacement);
        let exports = KernelTermExport::integer_export_count();
        let rewritten = rewrite.rewrite_proposition(&goal);
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.changed);
        assert_eq!(KernelTermExport::integer_export_count(), exports);
        let Proposition::Equal(Term::Integer(left), Term::Integer(right)) = rewritten else {
            panic!("Integer equality");
        };
        assert_eq!(left.root(), replacement.mathematical_root());
        assert_eq!(right.root(), Some(&after));
        assert!(!before.has_cached_native_argument());
        assert!(!after.has_cached_native_argument());
    }

    #[test]
    fn retained_integer_arithmetic_matches_native_variable_substitution() {
        let _session = VerificationSession::enter();
        let from = Variable(991900);
        let other = Variable(991901);
        for operator in [
            KernelIntegerOperator::Negate,
            KernelIntegerOperator::Add,
            KernelIntegerOperator::Subtract,
            KernelIntegerOperator::Multiply,
            KernelIntegerOperator::TruncatingQuotient,
            KernelIntegerOperator::TruncatingRemainder,
        ] {
            let count = if operator == KernelIntegerOperator::Negate {
                1
            } else {
                2
            };
            let children = [IntegerTerm::Variable(from), IntegerTerm::constant_i64(3)];
            let native = native(operator, &children[..count]);
            let root = KernelTerm::integer_operation(
                operator,
                vec![
                    KernelTerm::variable(KernelType::Integer, from),
                    KernelTerm::integer_literal(3.into()),
                ][..count]
                    .to_vec(),
            )
            .unwrap();
            for replacement in [IntegerTerm::constant_i64(7), IntegerTerm::Variable(other)] {
                for renamings in [BTreeMap::new(), BTreeMap::from([(from, Variable(991902))])] {
                    let mut baseline =
                        TermRewrite::for_integer_variables(from, &replacement, false, &renamings);
                    let expected = baseline.integer(&native);
                    let mut rewrite =
                        TermRewrite::for_integer_variables(from, &replacement, false, &renamings);
                    let exports = KernelTermExport::machine_export_count();
                    let was_cached = root.has_cached_native_argument();
                    let actual = rewrite
                        .shared_integer_operand(&root)
                        .expect("raw Integer arithmetic");
                    assert_eq!(root.has_cached_native_argument(), was_cached);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(rewrite.refusal_status(), baseline.refusal_status());
                    assert_eq!(actual.integer_native_compat().unwrap(), &expected);
                }
            }
        }
    }
    #[test]
    fn retained_integer_replacements_preserve_registered_and_structural_observations() {
        let _session = VerificationSession::enter();
        let from = Variable(991930);
        let address = Address::symbolic(Variable(991931));
        let memory = intern_memory(SymbolicMemory::new());
        let load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &address,
            LoadKind::Int32,
            4,
        );
        let replacements = [
            roots::int32_var(load),
            roots::read_root(
                MachineIntegerType::Int32,
                ProgramPoint::at(&memory),
                Box::new(address),
                LoadKind::Int32,
            ),
        ]
        .map(|machine| {
            IntegerTerm::from_machine(
                MachineIntegerType::Int32,
                crate::kernel::MachineOperandView::Shared(&machine),
            )
            .unwrap()
        });
        let root = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![
                KernelTerm::variable(KernelType::Integer, from),
                KernelTerm::integer_literal(3.into()),
            ],
        )
        .unwrap();
        let input = IntegerTerm::Add(
            IntegerTerm::Variable(from).into(),
            IntegerTerm::constant_i64(3).into(),
        );
        let mut outputs = Vec::new();
        for replacement in &replacements {
            let renamings = BTreeMap::new();
            let expected = TermRewrite::for_integer_variables(from, replacement, false, &renamings)
                .integer(&input);
            let mut rewrite =
                TermRewrite::for_integer_variables(from, replacement, false, &renamings);
            let exports = KernelTermExport::machine_export_count();
            let output = rewrite.shared_integer_operand(&root).unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            // Scope is queried through a fresh common condition, before any
            // native DTO read can warm a compatibility slot.
            let comparison = KernelTerm::integer_comparison(
                IntegerComparisonOperator::Equal,
                [output.clone(), KernelTerm::integer_literal(0.into())],
            )
            .unwrap();
            let proposition = Proposition::condition_is(
                StoredConditionTerm::from_root(comparison).unwrap(),
                true,
            );
            let mut actual_variables = BTreeSet::new();
            crate::kernel::prelude::collect_proposition_bitvector_variables(
                &proposition,
                &mut actual_variables,
            );
            let mut expected_variables = BTreeSet::new();
            crate::kernel::prelude::collect_integer_variables(&expected, &mut expected_variables);
            assert_eq!(actual_variables, expected_variables);
            let actual = output.integer_native_compat().unwrap();
            assert_eq!(actual, &expected);
            assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
            outputs.push(output);
        }
        assert_eq!(outputs.len(), 2); // Keep both observation spellings alive.
    }

    #[test]
    fn partial_integer_dispatch_does_not_admit_exact_mode_or_unsupported_guards() {
        let _session = VerificationSession::enter();
        let source = SharedIntegerTerm::from(IntegerTerm::Variable(Variable(991940)));
        let target = SharedIntegerTerm::from(IntegerTerm::constant_i64(7));
        let root = KernelTerm::variable(KernelType::Integer, Variable(991940));
        let mut exact = TermRewrite::for_integer_exact(&source, &target);
        assert!(exact.shared_integer_operand(&root).is_none());
        assert!(exact.refusal_status().is_none());
        assert!(!root.has_cached_native_argument());
        let guard = KernelTerm::fixture_call(
            KernelType::Bool,
            "unsupported_integer_rewrite_guard".into(),
            vec![],
        );
        let conditional = KernelTerm::integer_if_raw([guard, root.clone(), root.clone()]);
        let renamings = BTreeMap::new();
        let replacement = IntegerTerm::constant_i64(7);
        let mut variables =
            TermRewrite::for_integer_variables(Variable(991940), &replacement, false, &renamings);
        assert!(variables.shared_integer_operand(&conditional).is_none());
        assert!(variables.refusal_status().is_none());
        assert!(!conditional.has_cached_native_argument());
        // A more permissive read of the same root must not widen
        // admission in the partial reader through a memo hit.
        let resolved = variables.shared_fold_integer_child(&conditional).unwrap();
        assert_eq!(resolved, KernelTerm::integer_literal(7.into()));
        assert!(variables.shared_integer_operand(&conditional).is_none());
        assert!(variables.refusal().is_none());
    }
    #[test]
    fn retained_machine_observations_match_native_widths_literals_reads_and_changes() {
        let _session = VerificationSession::enter();
        let from = Variable(991970);
        let address = Address::new(
            AddressBase::Symbolic(Variable(991971)),
            crate::kernel::test_terms::int32_var_offset(from, 4),
        );
        let memory = intern_memory(SymbolicMemory::new());
        let read = roots::read_root(
            MachineIntegerType::Int32,
            ProgramPoint::at(&memory),
            Box::new(address),
            LoadKind::Int32,
        );
        let mut cases = Vec::new();
        for format in crate::kernel::machine_integer::FORMATS {
            let bits = format.bits();
            let mask = if bits == 128 {
                u128::MAX
            } else {
                (1u128 << bits) - 1
            };
            cases.extend([
                (format, roots::machine_variable(format, from)),
                (format, roots::machine_literal(format, 0)),
                (format, roots::machine_literal(format, mask)),
            ]);
        }
        // The observation may reject a numeric literal reading and retain its
        // original typed handle. Do not introduce a new signedness policy.
        cases.push((MachineIntegerType::Int64, roots::uint64_literal(u64::MAX)));
        cases.push((MachineIntegerType::Int32, read));
        for (format, machine) in cases {
            let input = IntegerTerm::Machine(
                crate::kernel::MachineOperandView::Shared(&machine).retain(format),
            );
            let root = KernelTermImport::default().integer(&input.clone().into());
            assert!(matches!(
                root.node(),
                KernelTermNode::MachineObservation { .. }
            ));
            for replacement in [
                crate::kernel::test_terms::int32_literal(7),
                crate::kernel::test_terms::int32_variable(991972),
            ] {
                for source in [
                    crate::kernel::proof::term_rewrite::machine_variable_root(from),
                    crate::kernel::test_terms::int32_variable(991973),
                ] {
                    let mut baseline = TermRewrite::for_bits_checked(&source, &replacement);
                    let expected = baseline.integer(&input);
                    let expected_debug = format!("{expected:?}");
                    let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
                    let exports = KernelTermExport::machine_export_count();
                    let was_cached = root.has_cached_native_argument();
                    let actual = rewrite.shared_integer_operand(&root);
                    assert_eq!(
                        rewrite.refusal_status(),
                        baseline.refusal_status(),
                        "format={format:?}"
                    );
                    let actual = actual.expect("selected numeric observation");
                    assert_eq!(
                        KernelTermExport::machine_export_count(),
                        exports,
                        "format={format:?}"
                    );
                    assert_eq!(root.has_cached_native_argument(), was_cached);
                    let output = actual.integer_native_compat().unwrap();
                    assert_eq!(output, &expected, "format={format:?}");
                    assert_eq!(format!("{output:?}"), expected_debug, "format={format:?}");
                }
            }
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_integer.rs");
}

#[cfg(test)]
mod conditional_tests {
    use super::*;

    #[test]
    fn retained_integer_conditionals_match_native_guard_scope_and_arm_rules() {
        let _session = VerificationSession::enter();
        let from = Variable(995100);
        let other = Variable(995101);
        let guard = Variable(995102);
        for condition in [
            crate::kernel::StoredConditionTerm::constant(false),
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::variable(guard),
            crate::kernel::StoredConditionTerm::boolean_equal_raw(
                crate::kernel::StoredConditionTerm::variable(guard),
                crate::kernel::StoredConditionTerm::variable(guard),
            ),
        ] {
            for no in [IntegerTerm::Variable(other), IntegerTerm::constant_i64(3)] {
                let input = IntegerTerm::If {
                    condition: condition.clone(),
                    then_term: IntegerTerm::Variable(from).into(),
                    else_term: no.into(),
                };
                let root = KernelTermImport::default().integer(&input.clone().into());
                for truth in [
                    StoredConditionTerm::constant(false),
                    StoredConditionTerm::constant(true),
                    crate::kernel::StoredConditionTerm::variable(Variable(995103)),
                ] {
                    let program = BTreeMap::from([(
                        guard,
                        TypedProgramValueReplacement::Root(
                            crate::kernel::proof::term_rewrite::bool_cast_root(&truth),
                        ),
                    )]);
                    let integers = BTreeMap::from([(from, IntegerTerm::Variable(other))]);
                    let algebraic = BTreeMap::new();
                    let mut baseline =
                        TermRewrite::for_typed_variables(&program, &integers, &algebraic);
                    let mut rewrite =
                        TermRewrite::for_typed_variables(&program, &integers, &algebraic);
                    for scoped in [false, true, false] {
                        let a = scoped.then(|| {
                            baseline.push_program_substitution_scope(guard, Variable(995104))
                        });
                        let b = scoped.then(|| {
                            rewrite.push_program_substitution_scope(guard, Variable(995104))
                        });
                        let c = scoped.then(|| {
                            baseline.push_integer_substitution_scope(from, Variable(995105), false)
                        });
                        let d = scoped.then(|| {
                            rewrite.push_integer_substitution_scope(from, Variable(995105), false)
                        });
                        let expected = baseline.integer(&input);
                        let exports = (
                            KernelTermExport::machine_export_count(),
                            KernelTermExport::integer_export_count(),
                        );
                        let cached = root.has_cached_native_argument();
                        let actual = rewrite.shared_integer_operand(&root).unwrap();
                        assert_eq!(
                            (
                                KernelTermExport::machine_export_count(),
                                KernelTermExport::integer_export_count(),
                            ),
                            exports,
                        );
                        assert_eq!(root.has_cached_native_argument(), cached);
                        assert_eq!(rewrite.changed, baseline.changed);
                        assert_eq!(rewrite.refusal(), baseline.refusal());
                        assert_eq!(
                            rewrite.reserved_variables, baseline.reserved_variables,
                            "Boolean guard names must not enter Integer source reservation"
                        );
                        let actual = KernelTermExport::default().integer(&actual).unwrap();
                        assert_eq!(
                            actual.as_ref(),
                            &expected,
                            "input={input:?}, scoped={scoped}"
                        );
                        assert_eq!(format!("{:?}", actual.as_ref()), format!("{expected:?}"));
                        if let Some(scope) = d {
                            rewrite.pop_integer_substitution_scope(scope);
                        }
                        if let Some(scope) = c {
                            baseline.pop_integer_substitution_scope(scope);
                        }
                        if let Some(scope) = b {
                            rewrite.pop_program_substitution_scope(scope);
                        }
                        if let Some(scope) = a {
                            baseline.pop_program_substitution_scope(scope);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn retained_integer_equal_native_arms_keep_the_left_producer() {
        let _session = VerificationSession::enter();
        let ProgramValue::Pointer(pointer) =
            crate::kernel::symbolic_call_result(ProgramType::Int32.ptr(), Variable(995120))
        else {
            unreachable!("typed pointer")
        };
        let calls = [false, true].map(|constant| {
            IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                "retained_if_arm".into(),
                vec![PureFunctionArgument::from(ProgramValue::Pointer(
                    pointer
                        .clone()
                        .with_declared_object_class(constant.then_some(
                            crate::kernel::effective_type::CAccessClass::Scalar(
                                crate::kernel::effective_type::CScalarClass::Int,
                            ),
                        )),
                ))],
            ))
        });
        assert_eq!(calls[0], calls[1]);
        let arms = calls
            .clone()
            .map(|call| KernelTermImport::default().integer(&call.into()));
        assert_ne!(arms[0], arms[1], "distinct retained pointer qualifiers");
        let from = Variable(995121);
        let to = Variable(995122);
        let input = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(995123)),
            then_term: IntegerTerm::Variable(from).into(),
            else_term: IntegerTerm::Variable(to).into(),
        };
        let root = KernelTermImport::default().integer(&input.clone().into());
        let program = BTreeMap::new();
        let integers = BTreeMap::from([(from, calls[0].clone()), (to, calls[1].clone())]);
        let algebraic = BTreeMap::new();
        let mut baseline = TermRewrite::for_typed_variables(&program, &integers, &algebraic);
        let expected = baseline.integer(&input);
        let mut rewrite = TermRewrite::for_typed_variables(&program, &integers, &algebraic);
        let actual = rewrite.shared_integer_operand(&root).unwrap();
        assert_eq!(
            actual.id(),
            arms[0].id(),
            "native equal-arm reduction retains the left producer"
        );
        assert!(!root.has_cached_native_argument());
        assert_eq!(rewrite.refusal(), baseline.refusal());
        assert_eq!(
            KernelTermExport::default()
                .integer(&actual)
                .unwrap()
                .as_ref(),
            &expected
        );
    }

    #[test]
    fn retained_integer_conditionals_skip_unreachable_literal_work_and_preserve_refusal() {
        let _session = VerificationSession::enter();
        let large = IntegerTerm::Constant(num_bigint::BigInt::from(1) << 1024usize);
        let guard = Variable(995140);
        for truth in [false, true] {
            for selected_large in [false, true] {
                let arms = if truth == selected_large {
                    [large.clone(), IntegerTerm::constant_i64(3)]
                } else {
                    [IntegerTerm::constant_i64(3), large.clone()]
                };
                let input = IntegerTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(guard),
                    then_term: arms[0].clone().into(),
                    else_term: arms[1].clone().into(),
                };
                let root = KernelTermImport::default().integer(&input.clone().into());
                let program = BTreeMap::from([(
                    guard,
                    TypedProgramValueReplacement::Root(
                        crate::kernel::proof::term_rewrite::machine_literal_root(
                            MachineIntegerType::UInt8,
                            u128::from(truth),
                        ),
                    ),
                )]);
                let integer = BTreeMap::new();
                let algebraic = BTreeMap::new();
                let (expected, native_refusal) =
                    crate::instrumentation::with_run_work_limit(128, || {
                        let mut rewrite =
                            TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                        let result = rewrite.integer(&input);
                        (result, rewrite.refusal())
                    });
                let exports = KernelTermExport::machine_export_count();
                let (result, refusal, reserved) =
                    crate::instrumentation::with_run_work_limit(128, || {
                        let mut rewrite =
                            TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                        let result = rewrite.shared_integer_operand(&root);
                        (result, rewrite.refusal(), rewrite.source_variables_reserved)
                    });
                assert!(
                    reserved,
                    "both arms' carrier collection completes before guard selection"
                );
                assert_eq!(refusal, native_refusal);
                assert_eq!(
                    refusal,
                    selected_large.then_some(RewriteRefusal::WorkExhausted)
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!root.has_cached_native_argument());
                if selected_large {
                    assert!(result.is_none());
                } else {
                    assert_eq!(
                        KernelTermExport::default()
                            .integer(&result.unwrap())
                            .unwrap()
                            .as_ref(),
                        &expected
                    );
                }
            }
        }
    }
    #[test]
    fn retained_dispatch_memos_do_not_widen_machine_input_domains() {
        let _session = VerificationSession::enter();
        let roots = [
            KernelTerm::variable(KernelType::Integer, Variable(995180)),
            KernelTerm::variable(KernelType::Bool, Variable(995181)),
        ];
        let mut rejected_after_caching = Vec::new();
        for root in roots {
            let mut rewrite = TermRewrite::empty();
            assert!(
                rewrite.shared_machine_operand(&root).is_none(),
                "cold numeric admission"
            );
            if root.ty() == &KernelType::Integer {
                rewrite.shared_integer_operand(&root).unwrap();
            } else {
                rewrite.shared_boolean_operand(&root).unwrap();
            }
            rejected_after_caching.push(rewrite.shared_machine_operand(&root).is_none());
            assert!(rewrite.refusal().is_none());
        }
        assert_eq!(
            rejected_after_caching,
            vec![true, true],
            "a retained result is not evidence of numeric input admission"
        );
    }
}
