//! Operation on an application's *typed* inputs. A slot's result sort is
//! independent of the enclosing call. In particular a pointer choice has
//! no single pointer descriptor, even when the call returns a scalar.
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Head, Operation, Payload, PointerSource, Read, Slot, Step, WalkError, WalkResult,
};

/// The active prefix of a chain of quantifiers being closed. Adding a
/// declaration costs a single indexed update. Each guard borrows the
/// current maps and the body borrows the final maps.
#[derive(Default)]
pub(in crate::kernel) struct ClosingNames {
    program: BTreeMap<Variable, TypedProgramValueReplacement>,
    integer: BTreeMap<Variable, IntegerTerm>,
    algebraic: BTreeMap<Variable, KernelTerm>,
}

impl ClosingNames {
    pub(in crate::kernel) fn insert(
        &mut self,
        sort: &Sort,
        from: Variable,
        binder: QuantifierBinder,
    ) {
        debug_assert!(!from.is_bound());
        match sort {
            Sort::Integer => {
                self.integer.insert(from, IntegerTerm::var(*binder));
            }
            Sort::Algebraic(ty) => {
                self.algebraic.insert(
                    from,
                    KernelTerm::variable(KernelType::Algebraic(ty.clone()), *binder),
                );
            }
            Sort::Condition | Sort::Bitvector32 | Sort::ProgramInteger(_) => {
                self.program
                    .insert(from, TypedProgramValueReplacement::Variable(*binder));
            }
            Sort::Pointer(_) => unreachable!("pointer and count are renamed together"),
        }
    }

    pub(in crate::kernel) fn apply(&self, body: &Proposition) -> Option<Proposition> {
        let mut rewrite = TermRewrite::for_typed_variable_roots(
            &self.program,
            &self.integer,
            std::borrow::Cow::Borrowed(&self.algebraic),
        );
        // Every replacement is a Bound identity above the tallest existing
        // quantifier in this guard or body. A pattern or range name cannot
        // have that identity. No capture reservation is needed here, and
        // scanning the growing prefix once per guard would be quadratic.
        rewrite.replacement_carriers = Some(CarrierVariables::default());
        let renamed = without_match_reduction(|| rewrite.substitute_proposition(body));
        if rewrite.refusal().is_some() {
            return None;
        }
        Some(if rewrite.replaced_anything() {
            renamed
        } else {
            body.clone()
        })
    }
}

impl TermRewrite<'_> {
    // The memory owner selects the new cell (or a registered replacement)
    // at the original site. The structural operation never visits a state.
    fn rewrite_opaque_read(&mut self, term: &KernelTerm) -> Option<KernelTerm> {
        let (KernelType::Algebraic(ty), KernelTermNode::AlgebraicRead(read)) =
            (term.ty(), term.node())
        else {
            return None;
        };
        let (point, address) = read.parts();
        let input = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::MemoryLoad {
                point: point.clone(),
                pointer: Box::new(address.written().ok()?.clone()),
            },
        };
        let output = self.algebraic(&input);
        Some(if input == output {
            term.clone()
        } else {
            KernelTermImport::default().algebraic(&output)
        })
    }

    /// Keep the written producer whenever it still produces the new
    /// complete value. A whole-value replacement has no such obligation.
    fn rewrite_pointer_input(
        &mut self,
        term: &KernelTerm,
        pointer: &SharedPointer,
    ) -> WalkResult<KernelTerm> {
        let view = pointer.written().map_err(|_| WalkError::Opaque)?;
        let written = view.as_ref();
        let ProgramValue::Pointer(next) = self.value(&ProgramValue::Pointer(written.clone()))
        else {
            return Err(WalkError::Invalid);
        };
        if next.shared().same_source_payload(written.shared()) {
            return Ok(term.clone());
        }
        if next.program_type() != written.program_type() || next.is_wide() != written.is_wide() {
            return Err(WalkError::Invalid);
        }
        let whole = self
            .pointer_value_exact
            .is_some_and(|(from, _)| written == from);
        if !whole && let Head::Input(Payload::Pointer(_, source)) = term.node().layer().head {
            match source {
                PointerSource::Read { .. } => {
                    if let Some(read) = KernelTerm::retained_pointer_read(&next) {
                        return Ok(read);
                    }
                }
                PointerSource::Call(call)
                    if let AddressBase::PureFunctionApplication(application) =
                        &next.address().base
                        && matches!(next.address().offset.view(), OffsetView::Constant(0))
                        && let Head::Call(name) = call.node().layer().head
                        && name == application.name()
                        && call.children().len() == application.arity() =>
                {
                    // The rewritten application owns both the new address
                    // and, for a slice, the count. Retain only its own slots.
                    if next.is_wide() && next.whole_slice_application().is_none() {
                        return Err(WalkError::Invalid);
                    }
                    return Ok(KernelTermImport::default().pointer_call(
                        application,
                        vec![None; application.arity()],
                        next.shared().clone(),
                    ));
                }
                _ => {}
            }
        }
        // The same address can acquire new access evidence. An address
        // change must never keep the old producer on the new payload.
        Ok(term.with_pointer_payload(next.shared().clone()))
    }

    /// A source can itself be a projection. Only its free names can be
    /// shadowed by a binder at the destination. The larger reservation set
    /// used when allocating fresh names also includes local declarations.
    pub(super) fn collect_algebraic_source(
        &mut self,
        source: AlgebraicOperand<'_>,
        free: &mut CarrierVariables,
    ) {
        use crate::kernel::primitives::structure::Visits;
        let root = self
            .algebraic_source
            .get_or_insert_with(|| source.kernel_operand());
        free.reserve_guard_names = true;
        free.include_bounds_widths = true;
        let result = root.visit_slots(Visits::Scoped, |term, scope| {
            if !free.charge_visit() {
                return Err(WalkError::Work);
            }
            // Registered loads, counts, addresses and native arguments
            // still need their carrier readers, even at a variable leaf.
            let layer = term.node().layer();
            match layer.head {
                Head::Input(_) | Head::Variable(_) => {}
                Head::Call(_) if term.captured_machine_application().is_some() => {}
                _ => return Ok(Step::Descend),
            }
            let mut local = CarrierVariables {
                budgeted: free.budgeted,
                ..CarrierVariables::for_congruence()
            };
            let names = if scope.frame().is_none() {
                &mut *free
            } else {
                &mut local
            };
            collect_typed_operand_carriers(std::slice::from_ref(term), names);
            if let Head::Input(Payload::Pointer(_, PointerSource::Read { address, .. })) =
                layer.head
            {
                collect_shared_address_carriers(address, names);
            }
            if names.exhausted() {
                return Err(WalkError::Work);
            }
            for (carrier, inputs, output) in [
                (
                    BindingCarrier::Program,
                    local.program_values,
                    &mut free.program_values,
                ),
                (BindingCarrier::Integer, local.integer, &mut free.integer),
                (
                    BindingCarrier::Algebraic,
                    local.algebraic,
                    &mut free.algebraic,
                ),
            ] {
                output.extend(
                    inputs
                        .into_iter()
                        .filter(|v| scope.position(*v, carrier).is_none()),
                );
            }
            Ok(Step::Done(()))
        });
        match result {
            Ok(()) => {}
            Err(WalkError::Work) => free.work_exhausted = true,
            Err(_) => self.unsupported_integer_scope = true,
        }
    }

    /// Replacements are terminal in the current lexical environment.
    fn exact_operand(&mut self, term: &KernelTerm) -> WalkResult<Option<KernelTerm>> {
        if self.source_disabled {
            return Ok(None);
        }
        if let Some((from, to)) = self.condition_exact
            && term.ty() == &KernelType::Bool
            && BooleanOperandView::Shared(term).syntax_equal(from)
        {
            return Ok(Some(to.root().clone()));
        }
        if let Some(replacement) = self.integer_replacement_at(term) {
            return if self.checked_work_exhausted() {
                Err(WalkError::Work)
            } else {
                Ok(Some(replacement))
            };
        }
        if let Some((source, replacement)) = self.algebraic
            && matches!(term.ty(), KernelType::Algebraic(ty) if ty == source.algebraic_type())
            && !source
                .variable()
                .is_some_and(|name| self.scope.algebraic.contains_key(&name))
        {
            let from = self
                .algebraic_source
                .get_or_insert_with(|| source.kernel_operand())
                .clone();
            if term
                .algebraic_syntax_equal_while(&from, || {
                    self.visit();
                    !self.checked_work_exhausted()
                })
                .ok_or(WalkError::Work)?
            {
                return Ok(Some(replacement.kernel_operand()));
            }
        }
        Ok(None)
    }

    /// Select a payload owner, or descend through ordinary slots. Owners
    /// of folds and matches freshen before traversing a body. Native words
    /// retain their width and application slots across observations.
    fn operand_input(&mut self, term: &KernelTerm) -> WalkResult<Option<KernelTerm>> {
        if let Some(replacement) = self.exact_operand(term)? {
            self.changed = true;
            return Ok(Some(replacement));
        }
        let mapped = match term.node().layer().head {
            Head::Fold(fold) if term.ty() == &KernelType::Integer => {
                self.retained_fold_in(fold).ok().map(KernelFold::into_term)
            }
            Head::Match(matched) if term.ty() == &KernelType::Integer => {
                self.rewrite_match_root(term, matched)
            }
            Head::Call(_)
                if term.ty() == &KernelType::Integer
                    && term.captured_machine_application().is_some() =>
            {
                let call = SharedIntegerTerm::from_root(term.clone());
                Some(self.integer_shared(&call).into_root())
            }
            Head::Call(_) if matches!(term.ty(), KernelType::Bool | KernelType::Integer) => {
                return Ok(None);
            }
            Head::If if term.pointer_choice_type().is_some() => return Ok(None),
            Head::Array(_)
            | Head::ObservedPointer
            | Head::Parameter
            | Head::Constructor(_)
            | Head::Package(_)
            | Head::AlgebraicCall(_) => return Ok(None),
            Head::If | Head::Atom if matches!(term.ty(), KernelType::Algebraic(_)) => {
                return Ok(None);
            }
            Head::Integer(_) | Head::If
                if term.ty() == &KernelType::Integer
                    && !self.comparison_arithmetic
                    && self.conditions.is_none()
                    && self.cited_conditions.is_none()
                    && self.integer_exact.is_none() =>
            {
                return Ok(None);
            }
            Head::Variable(name) if matches!(term.ty(), KernelType::Algebraic(_)) => {
                if let Some(mapped) = self.scope.algebraic.get(&name) {
                    Some(KernelTerm::variable(term.ty().clone(), *mapped))
                } else if let Some(value) = self
                    .typed_variables
                    .as_ref()
                    .and_then(|map| map.algebraic.get(&name))
                {
                    self.changed = true;
                    Some(value.clone())
                } else {
                    Some(term.clone())
                }
            }
            // An exact machine source can replace the entire match.
            Head::Match(matched)
                if matches!(term.ty(), KernelType::Algebraic(_))
                    || matches!(term.ty(), KernelType::Program(ty) if ty.is_pointer())
                    || (self.bitvector.is_none() || renaming())
                        && matches!(
                            term.ty(),
                            KernelType::Program(
                                ProgramType::Bool | ProgramType::Float32 | ProgramType::Float64
                            )
                        ) =>
            {
                self.rewrite_match_root(term, matched)
            }
            Head::Variable(name) if term.ty() == &KernelType::Bool => {
                Some(self.rewrite_boolean_variable(name).kernel_operand())
            }
            Head::Atom if term.ty() == &KernelType::Bool => Some(
                self.rewrite_boolean_literal(&BooleanOperandView::Shared(term).stored_field())
                    .kernel_operand(),
            ),
            Head::Input(Payload::Descriptor)
                if let Some(slot) = term.written_machine_slot()
                    && let Some(root) = slot.written_operand_root() =>
            {
                self.shared_machine_operand(root)
                    .map(|value| if &value == root { term.clone() } else { value })
            }
            Head::Input(Payload::Descriptor) if let Some(slot) = term.written_scalar_slot() => {
                let changed = self.rewrite_value_expression(&slot.clone().into());
                Some(if changed.retained().same_producer(slot) {
                    term.clone()
                } else if let Some(root) = changed.retained().root() {
                    root.clone()
                } else {
                    // A changed complete word requires its representation
                    // record. Materialize only that selected replacement.
                    let replacement = PureFunctionArgument::from(ProgramValue::from(changed));
                    KernelTermImport::for_exact_field_inputs().argument(&replacement)
                })
            }
            Head::Input(Payload::Descriptor) if let Some(original) = term.written_argument() => {
                let replacement = self.argument(original);
                Some(if Self::same_argument_producer(original, &replacement) {
                    term.clone()
                } else {
                    KernelTermImport::for_exact_field_inputs().argument(&replacement)
                })
            }
            Head::Input(Payload::Read(Read::Algebraic(_))) => self.rewrite_opaque_read(term),
            _ if term.ty() == &KernelType::Bool => {
                let field = BooleanOperandView::Shared(term).stored_field();
                let rewritten = self
                    .rewrite_boolean_field(&field)
                    .or_else(|| self.rewrite_stored_integer_comparison(&field))
                    .unwrap_or_else(|| self.rewrite_written_field(&field));
                Some(rewritten.kernel_operand())
            }
            _ if let Some(pointer) = term.pointer_payload() => {
                Some(self.rewrite_pointer_input(term, pointer)?)
            }
            _ if let Some(float) = FloatOperandView::from_shared(term) => {
                Some(self.float_root(float))
            }
            _ if term.ty().machine_integer_type().is_some() => self.shared_machine_operand(term),
            _ if term.ty() == &KernelType::Integer => {
                let value = SharedIntegerTerm::from_root(term.clone());
                Some(self.integer_shared(&value).into_root())
            }
            _ if term.ty() == &KernelType::Program(ProgramType::Bool) => {
                let value = term.boolean_value().ok_or(WalkError::Opaque)?;
                let rewritten = self.value(&value);
                Some(if value == rewritten {
                    term.clone()
                } else {
                    KernelTermImport::default().program_value(&rewritten)
                })
            }
            _ => None,
        };
        if self.checked_work_exhausted() {
            return Err(WalkError::Work);
        }
        Ok(Some(mapped.ok_or(WalkError::Opaque)?))
    }

    pub(super) fn conditional_input(
        &mut self,
        slot: Slot<'_>,
        choices: &mut Vec<ArmChoice>,
        partial: bool,
    ) -> WalkResult<Option<KernelTerm>> {
        if slot.index == 0 {
            let (guard, choice) = self
                .operand_guard(slot.value, partial)
                .ok_or(WalkError::Opaque)?;
            choices.push(choice);
            return Ok(Some(guard));
        }
        let choice = choices.last().ok_or(WalkError::Invalid)?;
        let skip = choice
            .selected
            .is_some_and(|selected| selected != slot.index);
        Ok(skip.then(|| slot.value.clone()))
    }

    pub(in crate::kernel) fn rewrite_operand(&mut self, root: &KernelTerm) -> Option<KernelTerm> {
        let result = root.fold_scoped(&mut OperandRewrite {
            rewrite: self,
            choices: Vec::new(),
        });
        match result {
            Ok(value) if self.refusal_status().is_none() => Some(value),
            Ok(_) => None,
            Err(WalkError::Work) => {
                self.integer_work_exhausted = true;
                None
            }
            Err(_) => {
                self.unsupported_integer_scope = true;
                None
            }
        }
    }

    fn operand_guard(
        &mut self,
        root: &KernelTerm,
        partial: bool,
    ) -> Option<(KernelTerm, ArmChoice)> {
        let (guard, preserve, keep_equal) = if partial {
            if self.collected_conditions.is_some() {
                return None;
            }
            let preserve = self.integer_variables.is_some()
                && crate::kernel::proof::fact_reasoning::is_literal_value_if_guard_root(root);
            let guard = self.shared_boolean_operand(root)?;
            let guard = if preserve {
                guard
            } else {
                common_boolean::folded_shared_machine_condition(guard)
            };
            (guard, preserve, preserve)
        } else {
            let original = StoredConditionTerm::from_root(root.clone())?;
            let keep_closed = self.preserves_closed_value_conditional(original.producer_view())
                && !original.producer_view().is_bool_value_form();
            let preserve = self.integer_exact.is_some() || keep_closed;
            let guard = self.rewrite_conditional_guard(&original, preserve);
            (guard.kernel_operand(), preserve, keep_closed)
        };
        if self.refusal_status().is_some() {
            return None;
        }
        let selected = if preserve {
            None
        } else {
            BooleanOperandView::Shared(&guard)
                .constant()
                .map(|value| if value { 1 } else { 2 })
        };
        Some((
            guard,
            ArmChoice {
                selected,
                keep_equal,
            },
        ))
    }
}

/// One entry per open conditional. A decided guard skips the unselected
/// arm before any work on its payload, including large literal charges.
pub(super) struct ArmChoice {
    pub(super) selected: Option<usize>,
    pub(super) keep_equal: bool,
}

struct OperandRewrite<'r, 'a> {
    rewrite: &'r mut TermRewrite<'a>,
    choices: Vec<ArmChoice>,
}

fn algebraic_choice(term: &KernelTerm) -> bool {
    matches!(term.ty(), KernelType::Algebraic(_))
        && matches!(term.node(), KernelTermNode::If { .. })
}

impl Operation for OperandRewrite<'_, '_> {
    type Value = KernelTerm;

    fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<KernelTerm>> {
        Ok(match self.rewrite.operand_input(term)? {
            Some(value) => Step::Done(value),
            None => Step::Descend,
        })
    }

    fn input(&mut self, parent: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<KernelTerm>> {
        if algebraic_choice(parent) {
            self.rewrite
                .conditional_input(slot, &mut self.choices, false)
        } else {
            Ok(None)
        }
    }

    fn finish(
        &mut self,
        term: &KernelTerm,
        _: &BindingStack,
        mut inputs: Vec<KernelTerm>,
    ) -> WalkResult<KernelTerm> {
        if algebraic_choice(term) {
            let choice = self.choices.pop().ok_or(WalkError::Invalid)?;
            if let Some(selected) = choice.selected {
                return Ok(inputs.swap_remove(selected));
            }
            // An exact rewrite can make both arms the very same term.
            // Logical lowering would return that term. Preserve the
            // explicitly retained closed guards as for Integer operands.
            // Equality here compares interned identities in constant time.
            if !choice.keep_equal && inputs[1] == inputs[2] {
                return Ok(inputs.swap_remove(1));
            }
        }
        term.rebuild(inputs).ok_or(WalkError::Invalid)
    }
}
