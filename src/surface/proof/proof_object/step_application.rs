//! Simple-step dispatch (`apply_step`) and checked frame application.

use super::*;
use crate::kernel::MachineBinaryOp;
use crate::kernel::{CompareRelation, MachineIntegerType};
use crate::kernel::{LoweringIntroduction, MachineOperandView, StoredConditionTerm};

/// Shift the existing aliases for this one name by one lexical level.
fn shift_intro_outer_bindings<T: Clone>(
    bindings: &mut PersistentBinderMap<T>,
    aliases: &[String],
    previous: Option<T>,
) {
    for pair in aliases.windows(2).rev() {
        if let Some(value) = bindings.get(&pair[0]).cloned() {
            bindings.insert(&pair[1], value);
        } else {
            bindings.remove(&pair[1]);
        }
    }
    if let Some(value) = previous {
        bindings.insert(&aliases[0], value);
    } else {
        bindings.remove(&aliases[0]);
    }
}

fn is_positive_predecessor_goal(proposition: &crate::kernel::Proposition) -> bool {
    let Some((
        crate::kernel::MachineIntegerType::Int32,
        crate::kernel::CompareRelation::LessThan,
        [left, right],
        true,
    )) = proposition.machine_comparison_operands()
    else {
        return false;
    };
    let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [value, amount])) =
        left.binary()
    else {
        return false;
    };
    signed_atom_matches(value, right) && amount.written_word32() == Some(1)
}

fn signed_atom_matches(left: MachineOperandView<'_>, right: MachineOperandView<'_>) -> bool {
    use crate::kernel::proof::signed_arithmetic::{SignedArithmeticAtom, canonical_atom_operand};
    use MachineBinaryOp as Op;
    use MachineIntegerType as T;
    let (Some(left), Some(right)) = (canonical_atom_operand(left), canonical_atom_operand(right))
    else {
        return false;
    };
    let mut pending = vec![(
        MachineOperandView::Shared(&left),
        MachineOperandView::Shared(&right),
    )];
    let mut visited = 0usize;
    while let Some((left, right)) = pending.pop() {
        visited += 1;
        if visited > 4096 {
            return false;
        }
        if let Some(literal @ (T::Int32 | T::Int64 | T::UInt64, _)) = left.written_literal_bits()
            && right.written_literal_bits() == Some(literal)
        {
            continue;
        }
        if let Some(name) = left.variable()
            && right.variable() == Some(name)
        {
            continue;
        }
        if let (Some(a), Some(b)) = (
            SignedArithmeticAtom::from_operand(left),
            SignedArithmeticAtom::from_operand(right),
        ) {
            if a != b {
                return false;
            }
            continue;
        }
        let (
            Some((T::Int32, op @ (Op::Add | Op::Subtract | Op::Multiply | Op::Remainder), [a, b])),
            Some((T::Int32, other, [c, d])),
        ) = (left.binary(), right.binary())
        else {
            return false;
        };
        if op != other {
            return false;
        }
        pending.push((a, c));
        pending.push((b, d));
    }
    true
}

fn signed_term_constant_value(term: MachineOperandView<'_>) -> Option<i64> {
    use MachineBinaryOp as Op;
    enum Task<'a> {
        Visit(MachineOperandView<'a>),
        Combine(Option<u64>, Op),
    }
    let mut pending = vec![Task::Visit(term)];
    let mut values = Vec::<i64>::new();
    let mut known = std::collections::HashMap::new();
    while let Some(task) = pending.pop() {
        match task {
            Task::Visit(term) => {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(bits) = term.written_word32() {
                    values.push(i64::from(bits as i32));
                    continue;
                }
                let id = match term {
                    MachineOperandView::Shared(root) => Some(root.id()),
                };
                if let Some(id) = id
                    && let Some(value) = known.get(&id)
                {
                    values.push(*value);
                    continue;
                }
                let (MachineIntegerType::Int32, op @ (Op::Add | Op::Subtract), [left, right]) =
                    term.binary()?
                else {
                    return None;
                };
                if op == Op::Subtract && signed_atom_matches(left, right) {
                    values.push(0);
                } else {
                    pending.push(Task::Combine(id, op));
                    pending.push(Task::Visit(right));
                    pending.push(Task::Visit(left));
                }
            }
            Task::Combine(id, op) => {
                let right = values.pop()?;
                let left = values.pop()?;
                let value = if op == Op::Add {
                    left.checked_add(right)?
                } else {
                    left.checked_sub(right)?
                };
                if let Some(id) = id {
                    known.insert(id, value);
                }
                values.push(value);
            }
        }
    }
    values.pop()
}

/// What arithmetic over the empty list of `deduce()` says in place of
/// "the listed premises": it listed none, and it never reads the context for
/// them.
const BARE_ARITHMETIC_HINT: &str = "`deduce()` reads no facts from the context, so pass the facts the goal depends on as arguments";

/// How `arithmetic` read each listed premise while planning over the Integer
/// linear fragment, written in the reader's own spelling.
///
/// A premise outside the fragment is skipped rather than refused, so a reader
/// whose evidence never entered the planner has to be told which premises did.
/// The two lists are the whole story: no ambient fact participates.
fn describe_integer_premise_reading(
    premises: &[crate::kernel::Proposition],
    surface_premises: &[SyntaxProposition],
) -> String {
    use crate::kernel::proof::integer_arithmetic::integer_affine_claim;
    let spelled = |index: usize| match surface_premises.get(index) {
        Some(premise) => format!(
            "{index}: `{}`",
            crate::surface::printing::source_click_proposition(premise)
        ),
        None => format!("{index}"),
    };
    let (read, skipped): (Vec<_>, Vec<_>) =
        (0..premises.len()).partition(|index| integer_affine_claim(&premises[*index]).is_some());
    let mut description = String::new();
    if read.is_empty() {
        description.push_str(
            "\n  no listed premise was read as an Integer linear claim, so nothing was combined",
        );
    } else {
        description.push_str(&format!(
            "\n  read as Integer linear claims: {}",
            read.iter()
                .copied()
                .map(spelled)
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    if !skipped.is_empty() {
        description.push_str(&format!(
            "\n  skipped, not an Integer linear claim: {}",
            skipped
                .iter()
                .copied()
                .map(spelled)
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    description
}

/// Classify the failure of the bounded arithmetic planner without reviving a
/// whole-goal checker.  The planner intentionally returns only `None`; this
/// small, iterative shape scan keeps the established diagnostics useful for
/// unsupported nonlinear products and for goals whose machine operations lack
/// enough definedness evidence.
pub(super) fn signed_goal_shape_flags(goal: &crate::kernel::Proposition) -> Option<(bool, bool)> {
    // Both polarities have the same operand shape.
    let inner = match goal {
        Proposition::Not(body) => body.as_ref(),
        other => other,
    };
    let (MachineIntegerType::Int32 | MachineIntegerType::UInt32, _, [left, right], _) =
        inner.machine_comparison_operands()?
    else {
        return None;
    };
    let mut machine_operation = false;
    let mut nonlinear = false;
    use MachineBinaryOp as Op;
    use MachineIntegerType as T;
    let mut pending = vec![left, right];
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = pending.pop() {
        if let MachineOperandView::Shared(root) = term
            && !seen.insert(root.id())
        {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        match term.binary() {
            Some((
                T::Int32,
                op @ (Op::Add
                | Op::Subtract
                | Op::Multiply
                | Op::Divide
                | Op::Remainder
                | Op::ShiftLeft
                | Op::ShiftRight),
                [left, right],
            ))
            | Some((T::UInt32, op @ Op::ShiftRight, [left, right])) => {
                machine_operation = true;
                if op == Op::Multiply
                    && signed_term_constant_value(left).is_none()
                    && signed_term_constant_value(right).is_none()
                {
                    nonlinear = true;
                }
                pending.extend([left, right]);
            }
            Some((T::Int32, Op::BitwiseAnd | Op::BitwiseOr | Op::BitwiseXor, children)) => {
                pending.extend(children)
            }
            _ => {
                if let Some((T::Int32, _, inner)) = term.unary() {
                    pending.push(inner);
                } else if let Some((_, arguments)) = term.word_call() {
                    for index in 0..arguments.len() {
                        pending.push(arguments.get(index)?);
                    }
                }
            }
        }
    }
    Some((nonlinear, machine_operation))
}

/// Whether a held `uint32` order goal has a plain variable as an operand.
fn unsigned_order_names_a_variable(goal: &crate::kernel::Proposition) -> bool {
    matches!(goal.machine_comparison_operands(), Some((MachineIntegerType::UInt32, relation, operands, true)) if
        relation != CompareRelation::Equal && operands.iter().any(|operand| operand.variable().is_some()))
}

/// The bare application that a planned theorem step proposes for expansion.
fn chosen_step_text(step: &ProofStep) -> Option<String> {
    if !matches!(step, ProofStep::ApplyPlannedTheorem { .. }) {
        return None;
    }
    let certificate = ProofCertificate::from_steps(vec![step.clone()]).ok()?;
    let text =
        crate::surface::printing::format_partial_tactic_sequence(&certificate.to_proof_tactics());
    Some(text.split_whitespace().collect::<Vec<_>>().join(" "))
}

impl<'a> Proof<'a> {
    /// Under `CLICK_RAISE_LOWER_CENSUS`, records whether each fact this step
    /// added, and the goal it leaves focused, raises to a checked Surface form.
    fn record_raise_lower_census(&self, next: &Self, tactic: &str, written: bool) {
        use crate::surface::proof::raise_lower_census as census;
        // A step that closes its goal leaves no proof state to hold its
        // facts, and raising reads the focused goal's facts.
        if next.focused_branch().is_none() || next.focused_discharged() {
            return;
        }
        let added = self
            .focused_branch()
            .zip(next.focused_branch())
            .and_then(|(before, after)| after.state.facts.introduced_since(&before.state.facts));
        let added = added
            .as_deref()
            .unwrap_or_else(|| next.state().added_facts());
        // Kernel authority is checked context, not a proof-state fact.
        for fact in added
            .iter()
            .filter(|fact| !fact.is_kernel_authority())
            .take(64)
        {
            // The census charges no tactic budget and keeps no search note,
            // so the proof and its report are the run's without it.
            let scope = crate::surface::proof::attempt::search_scope("raise-lower census");
            let spelled = crate::instrumentation::without_charging(|| {
                crate::surface::proof::ProofSearch::resolve_solve_premises(
                    next,
                    std::slice::from_ref(fact),
                    &[],
                )
                .is_some_and(|spelled| spelled.len() == 1)
            });
            drop(scope.finish());
            census::record(
                spelled,
                "fact",
                &census::kind(fact),
                self.claim_label().as_str(),
                tactic,
                written,
                &next.render_kernel_proposition(fact),
            );
        }
        if let Some(goal) = next.goal() {
            census::record(
                next.written_goal().is_some(),
                "goal",
                &census::kind(goal),
                self.claim_label().as_str(),
                tactic,
                written,
                &next.render_kernel_proposition(goal),
            );
            // The goal's on-demand spelling, as expansion would write it.
            let scope = crate::surface::proof::attempt::search_scope("raise-lower census");
            let spelling = crate::instrumentation::without_charging(|| next.goal_spelling());
            drop(scope.finish());
            if let Some(spelling) = spelling {
                census::record(
                    true,
                    "spelling",
                    &census::kind(goal),
                    self.claim_label().as_str(),
                    tactic,
                    written,
                    &crate::surface::printing::source_click_proposition(&spelling),
                );
            }
        }
    }

    /// Under `CLICK_RAISE_LOWER`, raises each fact this step added, and the
    /// goal it leaves focused, at the step's fixed state, lowers the spelling
    /// again, and records how the round trip ended.
    fn record_raise_lower_audit(&self, next: &Self, tactic: &str) {
        if next.focused_branch().is_none() || next.focused_discharged() {
            return;
        }
        let added = self
            .focused_branch()
            .zip(next.focused_branch())
            .and_then(|(before, after)| after.state.facts.introduced_since(&before.state.facts));
        let added = added
            .as_deref()
            .unwrap_or_else(|| next.state().added_facts());
        let facts = added
            .iter()
            .filter(|fact| !fact.is_kernel_authority())
            .take(64)
            .map(|fact| ("fact", fact));
        let goal = next.goal().map(|goal| ("goal", goal));
        for (role, original) in facts.chain(goal) {
            next.record_raise_lower_proposition(role, original, tactic);
        }
    }

    /// Audits one whole proposition in the proof that holds it.
    pub(super) fn record_raise_lower_proposition(
        &self,
        role: &str,
        original: &Proposition,
        tactic: &str,
    ) {
        use crate::surface::proof::raise_lower_audit::{self as audit, RoundTrip};
        use crate::surface::proof::raise_lower_census::kind;
        // Lowering stops at a limit the audited step already reached, though
        // the audit charges nothing. That says nothing about the raised form.
        if crate::instrumentation::without_charging(crate::instrumentation::deadline_exceeded) {
            return;
        }
        let scope = crate::surface::proof::attempt::search_scope("raise-lower audit");
        let ((outcome, raised, lowered, owes), reasons) = audit::collecting_reasons(|| {
            crate::instrumentation::without_charging(|| {
                // A pure proof (a theorem, a lemma, a termination check) raises
                // and lowers in its own context; only a program proof needs a
                // fixed state to raise at.
                if !matches!(self.context.as_ref(), super::ProofContext::Pure(_))
                    && self.premise_fixed_state_view().is_none()
                {
                    return (
                        RoundTrip::NoState,
                        String::new(),
                        String::new(),
                        String::new(),
                    );
                }
                // Raise as goal presentation does: with the path's recorded
                // points and its entry state, so `at(point, ..)`, `old(..)`
                // and `<call>.result` forms are available.
                let Some(surface) = self.structural_proposition_candidate(original) else {
                    audit::note_unspelled_reason();
                    return (
                        RoundTrip::Unraised,
                        String::new(),
                        String::new(),
                        String::new(),
                    );
                };
                audit::discard_raising_reasons();
                let raised = crate::surface::printing::source_click_proposition(&surface);
                // Definedness is an obligation: a raised form whose
                // evaluation conditions are not premises here still lowers,
                // and owes them.
                let lowered = self.lower_proposition_spelling_owing(&surface);
                match lowered {
                    Err(error) => {
                        audit::note_reason(|| audit::lowering_reason(error.message()));
                        (RoundTrip::Unlowered, raised, String::new(), String::new())
                    }
                    Ok((lowered, owed)) => {
                        let owes = owed
                            .iter()
                            .map(|obligation| {
                                self.render_kernel_proposition(obligation.proposition())
                            })
                            .collect::<Vec<_>>()
                            .join("; ");
                        match audit::classify(original, &lowered) {
                            RoundTrip::Differs => (
                                RoundTrip::Differs,
                                raised,
                                self.render_kernel_proposition(&lowered),
                                owes,
                            ),
                            outcome => (outcome, raised, String::new(), owes),
                        }
                    }
                }
            })
        });
        drop(scope.finish());
        audit::record(
            outcome,
            role,
            &kind(original),
            self.claim_label(),
            tactic,
            &self.render_kernel_proposition(original),
            &raised,
            &lowered,
            &reasons,
            &owes,
        );
    }

    /// Retain the call spelling for a checked call in the proof trace.
    fn trace_call_source(
        &self,
        step: &ProofStep,
    ) -> Option<crate::surface::proof_trace::TraceCallSource> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return None;
        };
        let call = match step {
            ProofStep::StepCall(transport) => transport.to_string(),
            ProofStep::StepContract(application) => format!("step({})", application.name),
            ProofStep::Step | ProofStep::StepBind(_) => {
                let execution = self.execution()?;
                let (_, _, statement, _) = next_top_level_statement_from_frontier_position(
                    execution.view(),
                    &execution.core.state,
                    context.function,
                    context.arguments,
                    context.claim_label.printed(),
                    context.tactic_index,
                    "step",
                )
                .ok()?;
                let callee = match statement {
                    ProgramStatement::CallConstruct { function_name, .. }
                    | ProgramStatement::Call { function_name, .. }
                    | ProgramStatement::CallResult { function_name, .. } => function_name,
                    _ => return None,
                };
                format!("step({callee}(...))")
            }
            _ => return None,
        };
        Some(crate::surface::proof_trace::TraceCallSource { call })
    }

    /// Read only the changed fact/resource keys, and only under an explicit
    /// trace request. The checked successor and its certificate are untouched.
    pub(super) fn record_checked_trace_step(
        &self,
        next: &Self,
        tactic: &str,
        call_source: Option<crate::surface::proof_trace::TraceCallSource>,
        chosen: Option<String>,
        fact_limit: usize,
        read_checkpoint: Option<&crate::kernel::ReadEqualityCheckpoint>,
    ) {
        let location = self
            .site()
            .path()
            .unwrap_or_else(|| format!("checked step {}", next.node.depth));
        let mut detail = crate::surface::proof_trace::TraceStep {
            header: format!(
                "\n    {location}: {}",
                call_source
                    .as_ref()
                    .map_or(tactic, |call| call.call.as_str())
            ),
            source_tactic_path: self.site().source_tactic_path(),
            call_source,
            facts: Vec::new(),
            more_facts: 0,
            frontier: None,
            load: None,
            read_equalities: Vec::new(),
            read_context_changed: false,
            transport: None,
            resources: Vec::new(),
            more_resources: 0,
            origin: crate::surface::proof_trace::smart_origin(),
            chosen,
            forgotten_cells: Vec::new(),
        };
        if tactic == "transport"
            && let [source, target] = next.state().checked_facts()
        {
            detail.transport = Some([
                next.checked_trace_fact(source.clone()),
                next.checked_trace_fact(target.clone()),
            ]);
        }
        if let Some(checkpoint) = read_checkpoint
            && let Some(branch) = next.focused_branch().or_else(|| self.focused_branch())
        {
            let admitted = branch
                .state
                .facts
                .assumptions()
                .read_equalities_since(checkpoint);
            detail.read_context_changed = admitted.context_changed;
            detail.read_equalities = admitted
                .equalities
                .into_iter()
                .map(|kernel| next.checked_trace_fact(kernel))
                .collect();
        }
        let added = self
            .focused_branch()
            .zip(next.focused_branch())
            .and_then(|(before, after)| after.state.facts.introduced_since(&before.state.facts));
        let added = added
            .as_deref()
            .unwrap_or_else(|| next.state().added_facts());
        let visible = added
            .iter()
            .filter(|fact| crate::surface::proof_trace::visible_checked_fact(fact));
        for fact in visible.clone().take(fact_limit) {
            detail.facts.push(next.checked_trace_fact(fact.clone()));
        }
        detail.more_facts = visible.count().saturating_sub(fact_limit);
        if let (Some(before), Some(after)) = (self.branch_execution(), next.branch_execution()) {
            // The cells this step dropped beside its own stores: the diff of
            // the two memories visits only the changed cells, and at most
            // `TRACE_FORGOTTEN_CELL_LIMIT` pairs are kept.
            detail.forgotten_cells =
                crate::kernel::search::store_separation::cells_forgotten_beside_stores(
                    before.core.state.memory(),
                    after.core.state.memory(),
                    TRACE_FORGOTTEN_CELL_LIMIT,
                )
                .into_iter()
                .map(
                    |forgotten| crate::surface::proof_trace::TraceForgottenCell {
                        spelled: [&forgotten.cell, &forgotten.store].map(|pointer| {
                            crate::surface::diagnostics::describe_source_cell_at_state(
                                pointer,
                                &before.core.state,
                            )
                        }),
                        cell: forgotten.cell,
                        store: forgotten.store,
                        indices_differ: forgotten.indices_differ,
                    },
                )
                .collect();
            let before_frontier = &before.core.frontier;
            let after_frontier = &after.core.frontier;
            let before_position = trace_frontier(before_frontier);
            let after_position = trace_frontier(after_frontier);
            if before_position != after_position && detail.call_source.is_none() {
                detail.frontier = Some(
                    match self.context.as_ref() {
                        ProofContext::Execution(context) => {
                            next_top_level_statement_from_frontier_position(
                                before.view(),
                                &before.core.state,
                                context.function,
                                context.arguments,
                                context.claim_label.printed(),
                                context.tactic_index,
                                "step",
                            )
                            .ok()
                            .map(|(_, _, statement, _)| {
                                format!("steps through: {}", trace_statement_head(&statement))
                            })
                        }
                        _ => None,
                    }
                    .unwrap_or_else(|| {
                        format!("C frontier: {before_position} -> {after_position}")
                    }),
                );
            }
            // Inspect only this accepted step's new evidence, never its history.
            // The statement theorem retains the actual read state after entry
            // initialization and resource preparation, which the frontier alone
            // need not represent.
            if let (Some(old), Some(new)) = (
                before.core.execution_evidence().get(0),
                after.core.execution_evidence().get(0),
            ) {
                for event in new.recent(new.len().saturating_sub(old.len())) {
                    let crate::kernel::proof::CheckedExecutionEvent::Statement(theorem) = event
                    else {
                        continue;
                    };
                    let mut conclusion = theorem.proposition();
                    while let Proposition::Implies(_, body) = conclusion {
                        conclusion = body;
                    }
                    detail.load =
                        trace_function_pointer_load(conclusion, self.facts().assumptions());
                    break;
                }
            }
            let reached_state = after.core.reached_state();
            let before = before.core.reached_state().resources();
            let after = after.core.reached_state().resources();
            if let Some(changed) = after.changed_facts_since(before) {
                for fact in changed.iter().take(8) {
                    let old = before.exact_count(fact);
                    let new = after.exact_count(fact);
                    if old != new {
                        let description = match self.context.as_ref() {
                            ProofContext::Execution(context) => {
                                trace_resource_fact(fact, context, reached_state)
                            }
                            _ => crate::surface::proof_diagnostics::render::render_resource_fact_diagnostic(
                                fact,
                                ParameterBinding::default(),
                            ),
                        };
                        detail
                            .resources
                            .push(crate::surface::proof_trace::TraceResourceChange {
                                before: old,
                                after: new,
                                description,
                            });
                    }
                }
                if changed.len() > 8 {
                    detail.more_resources = changed.len() - 8;
                }
            }
        }
        crate::surface::proof_trace::record(
            crate::surface::proof_trace::trace_node_key(&next.node),
            detail,
        );
    }

    /// Both direct frame checking and generation of a narrower cell
    /// separation use these same indexed endpoints.
    pub(in crate::surface::proof) fn observation_regions(
        &self,
        frame: FixedStateFrame<'_>,
    ) -> Vec<CodeRegionRef> {
        let records = frame.recorded_states;
        let mut regions =
            crate::surface::proof::smart_closures::regions_naming_goal_reads(self, records);
        if let Some(index) = records.latest_statement() {
            regions.push(CodeRegionRef::Region(index));
        }
        if let Some(region) =
            records.region_writing_memory(&crate::kernel::intern_memory_ref(frame.state.memory()))
        {
            regions.push(region.clone());
        }
        regions
    }

    /// Select the observed cell from the goal and replay the checked frame rule.
    /// No ambient compositions or candidate resources are enumerated. The
    /// regions come from the kernel goal's reads and memory states; a
    /// resource field is selected by lowering the goal's raised spelling.
    fn close_separated_observation(&self) -> Option<KernelProofHandle> {
        let goal = self.goal()?;
        let observation = match goal {
            Proposition::Equal(..)
            | Proposition::ResourceViewable { .. }
            | Proposition::MemoryLoadable { .. }
            | Proposition::MemoryReadDefined { .. } => true,
            _ => crate::kernel::proof::preservation::compares_observations(goal),
        };
        if !observation {
            return None;
        }
        if let Some(closed) = self.state.apply_preserve_call_read() {
            return Some(closed);
        }
        let facts = self.facts().implicit_transport_assumptions();
        if !facts.has_nonmemory_separations() {
            return None;
        }
        let view = self.premise_fixed_state_view()?;
        let records = view.fixed_state.recorded_states;
        let regions = self.observation_regions(view.fixed_state);
        if let Some(ok) = self.preserve_from_regions(facts, records, &regions, None) {
            return Some(ok);
        }
        // A resource field is selected while lowering; the term holds only
        // the field's value. Lower the raised spelling to select it.
        let spelling = self.goal_spelling()?;
        let fields = crate::kernel::TransportFieldScope::enter();
        self.lower_surface_proposition(&spelling, "frame goal")
            .ok()?;
        let field = fields.selected().ok()??;
        self.preserve_from_regions(facts, records, &regions, Some(field))
    }

    /// The frame rule over the regions the goal's own reads name that are one
    /// call each and may write unnamed memory, where a footprint separation
    /// is stated: indexed lookups only.
    fn close_across_named_calls(&self) -> Option<KernelProofHandle> {
        let facts = self.facts().implicit_transport_assumptions();
        let goal = self.goal()?;
        if !facts.has_nonmemory_separations()
            || !crate::kernel::proof::preservation::compares_observations(goal)
        {
            return None;
        }
        let view = self.premise_fixed_state_view()?;
        let records = view.fixed_state.recorded_states;
        let mut regions =
            crate::surface::proof::smart_closures::regions_naming_goal_reads(self, records);
        regions.retain(|region| {
            matches!(records.footprint(region), Ok(Resource::Footprint(footprint))
                if footprint.writes_unnamed_across_one_call())
        });
        if regions.is_empty() || self.facts().available(goal) {
            return None;
        }
        self.preserve_from_regions(facts, records, &regions, None)
    }

    /// Replay the frame rule over each region's footprint and the observed
    /// cell or field.
    fn preserve_from_regions(
        &self,
        facts: &PureFactContext,
        records: &RecordedStates,
        regions: &[CodeRegionRef],
        field: Option<crate::kernel::TransportFieldSelection>,
    ) -> Option<KernelProofHandle> {
        let goal = self.goal()?;
        let mut seen = BTreeSet::new();
        for region in regions {
            let Ok(fp) = records.footprint(region) else {
                continue;
            };
            if !seen.insert(fp.clone()) {
                continue;
            }
            let cell = crate::kernel::proof::preservation::observation_resource(&fp, goal, field);
            let indexed = match &cell {
                Some(Resource::Memory(range)) => facts.separated_access(&fp, range.start_pointer()),
                None => facts.separated_view(&fp, goal),
                _ => None,
            };
            for resource in cell.iter().chain(indexed) {
                let sep = Proposition::ResourceSeparate {
                    left: Box::new(fp.clone()),
                    right: Box::new(resource.clone()),
                };
                if let Ok(ok) = self.state.apply_preserve(&sep, field) {
                    return Some(ok);
                }
            }
        }
        None
    }

    /// Apply the exact partition rule to each written separation of a resource
    /// described in an earlier state, in the state recorded there. The two
    /// owners were separate then, and the description covers those bytes
    /// whatever has happened since. The function's entry is asked first: a
    /// later point with the same memory can stand after an unfold. At most
    /// two indexed lookups per operand besides.
    fn with_separations_of_recorded_owners(
        &self,
        mut facts: PureFactStore,
        goal: &Proposition,
    ) -> PureFactStore {
        let (entry, records) = match self.context.as_ref() {
            ProofContext::Pure(_) => return facts,
            ProofContext::FixedState(context) => (
                Some(context.fixed_state.pre_state),
                context.fixed_state.recorded_states,
            ),
            ProofContext::Execution(context) => {
                let records = match self.focused_outcome_data() {
                    Some(outcome) => &outcome.presentation.recorded_states,
                    None => match self.execution() {
                        Some(execution) => &execution.presentation.recorded_states,
                        None => return facts,
                    },
                };
                (context.constants.function_entry_state.as_ref(), records)
            }
        };
        let mut pending = vec![goal];
        while let Some(part) = pending.pop() {
            match part {
                Proposition::And(left, right) => pending.extend([right.as_ref(), left.as_ref()]),
                Proposition::ResourceSeparate { left, right } => {
                    let recorded = [left.moment(), right.moment()]
                        .into_iter()
                        .flatten()
                        .flat_map(|moment| {
                            let entry = entry.filter(|state| moment.is_of(state));
                            entry
                                .into_iter()
                                .chain(records.point_describing(moment).map(|(_, state)| state))
                        });
                    for recorded in recorded {
                        if facts.contains(part) {
                            break;
                        }
                        facts = facts.with_exact_partition_separation(part, recorded);
                    }
                }
                _ => {}
            }
        }
        facts
    }

    /// Prefer ordinary facts and partition separation before lowering the read again.
    pub(super) fn apply_close_by_fact(&self) -> Result<KernelProofHandle, ClickError> {
        // Comparing the goal with every earlier fact about the same cell
        // resolves both reads each time. A stated separation answers at once.
        if let Some(closed) = self.close_across_named_calls() {
            return Ok(closed);
        }
        let context = match self.context.as_ref() {
            ProofContext::FixedState(_) => PropositionKnownContext::Pure,
            ProofContext::Execution(_) => PropositionKnownContext::Materialized,
            ProofContext::Pure(_) => PropositionKnownContext::Exact,
        };
        // A completed outcome owns its post-state; the execution branch may
        // still retain an earlier frontier. Never use that stale partition.
        let resources = match self.context.as_ref() {
            ProofContext::Pure(_) => None,
            ProofContext::FixedState(context) => Some(context.fixed_state.state),
            ProofContext::Execution(_) => match self.focused_outcome_data() {
                Some(outcome) => Some(&*outcome.core.state),
                None => self.execution().map(|execution| &*execution.core.state),
            },
        };
        let state = if let (Some(goal), Some(held)) = (self.goal(), resources) {
            let facts = self.facts().with_exact_partition_separation(goal, held);
            let facts = self.with_separations_of_recorded_owners(facts, goal);
            let facts = facts.with_containments_in_held_owners(goal, held);
            let facts = facts.with_separations_of_containers(goal);
            // The goal can name part of a range the partition owns whole. Ask
            // once, of the goal as written: a search can rewrite it to many
            // others, and a miss would cost it this lookup for each.
            let facts = if crate::surface::proof::smart_closures::closing_rewritten_goal() {
                facts
            } else {
                facts.with_selected_held_resource_separation(goal, held)
            };
            self.state
                .replace_focused_obligation_and_facts(
                    self.focused_obligation()
                        .expect("a proposition goal is focused")
                        .clone(),
                    facts,
                )
                .map_err(|_| self.step_error("known requires an open goal"))?
        } else {
            self.state.clone()
        };
        state
            .apply_close_by_fact(context)
            .or_else(|err|self.close_separated_observation().ok_or(err))
            .map_err(|error| match error {
                PropositionCloseError::NotProposition => {
                    self.step_error("`close()` requires a proposition goal")
                }
                PropositionCloseError::Unavailable => {
                    let detail = self
                        .goal()
                        .map(|goal| format!(": current goal is {}", describe_known_goal(goal)))
                        .unwrap_or_default();
                    self.step_error(format!(
                        "`close()` requires the current goal as an available semantic fact{detail}"
                    ))
                }
                PropositionCloseError::UnavailableSide(side) => {
                    self.step_error_with_requirement(
                        "`close()` closes a conjunction when every side is an available fact and a disjunction when one side is; a required side is not available",
                        None,
                        Some(("missing exact fact", Box::new(side), None)),
                    )
                }
                _ => unreachable!("kernel returned an unrelated known error"),
            })
    }

    pub(in crate::surface::proof) fn arithmetic_refusal(
        &self,
        surface_premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Proof<'a>, ClickError> {
        // A ranking decrease compares the loop-head value with its checked
        // predecessor.  At the back edge the ordinary spelling of a loop
        // invariant re-lowers against the post-body state, whereas this
        // obligation's `n` is the retained iteration-entry value.  Preserve
        // that distinction in the certificate's source premises; the
        // state annotation is checked by the normal direct lowering path.
        let anchored_surface_premises = if self.goal().is_some_and(is_positive_predecessor_goal)
            && let ProofContext::Execution(context) = self.context.as_ref()
            && let Some(bundle) = context.constants.invariant_body_context.as_deref()
            && let Some(selector) = bundle.iteration_entry_selector.as_ref()
        {
            // The anchored spellings state other facts than the cited ones,
            // so each is lowered at its anchor.
            let spellings = surface_premises
                .iter()
                .map(|premise| {
                    surface_at_program_point(&premise.spelling, selector)
                        .unwrap_or_else(|_| premise.spelling.clone())
                })
                .collect::<Vec<_>>();
            let premises = spellings
                .iter()
                .map(|premise| self.lower_cited_surface_proposition(premise, "`deduce` premise"))
                .collect::<Result<Vec<_>, _>>()?;
            crate::surface::proof::smart_closures::CitedPremise::pairs(premises, spellings)
        } else {
            surface_premises.to_vec()
        };
        let premises = anchored_surface_premises
            .iter()
            .map(|premise| premise.kernel.clone())
            .collect::<Vec<_>>();
        let anchored_surface_premises =
            crate::surface::proof::smart_closures::CitedPremise::spellings(
                &anchored_surface_premises,
            );
        for (index, premise) in premises.iter().enumerate() {
            if !self.facts().listed_premise_available(premise, &[], false) {
                return Err(
                    self.step_error(format!("`deduce` premise {index} is not exactly available"))
                );
            }
        }
        // A checked rewrite can outlive its syntactic goal template. Recover
        // the arithmetic claim from the actual goal and the root's indexed
        // parameter values, without scanning parameters at every step.
        // A goal in the mathematical `Integer` linear fragment never reaches
        // the signed int32 planner, so reporting that planner's precondition
        // for it names a fragment the goal is not in and sends the reader
        // hunting for an int32 mistake. Say which fragment was recognized and
        // how each listed premise was read inside it.
        if let Some(goal) = self.goal()
            && crate::kernel::proof::integer_arithmetic::written_integer_affine_claim(goal)
        {
            if let Some(plan) = crate::surface::checking::plan_arithmetic(
                crate::surface::checking::ArithmeticEngine::IntegerAffine,
                goal,
                &premises,
            )
            .and_then(crate::surface::checking::ArithmeticPlan::integer_affine)
            {
                return Err(self.step_error(format!(
                    "arithmetic found a {}-node Integer composition, but could not emit its ordinary proof; this is a Click rendering gap, not a missing premise",
                    plan.nodes.len()
                )));
            }
            if premises.is_empty() {
                return Err(self.step_error(format!(
                    "arithmetic read the current goal as an Integer linear claim, which does not hold on its own; {BARE_ARITHMETIC_HINT}"
                )));
            }
            return Err(self.step_error(format!(
                "arithmetic read the current goal as an Integer linear claim; no combination of the listed premises proves it{}",
                describe_integer_premise_reading(&premises, &anchored_surface_premises)
            )));
        }
        if let Some(goal) = self.goal() {
            let unsigned_order = crate::surface::checking::is_unsigned_order_goal(goal);
            if crate::kernel::proof::signed_arithmetic::signed_arithmetic_claim(goal).is_none()
                && !unsigned_order
            {
                return Err(self.step_error(
                    "arithmetic requires a supported signed int32 comparison or equality goal",
                ));
            }
            if let Some((nonlinear, machine_operation)) = signed_goal_shape_flags(goal) {
                if nonlinear {
                    return Err(self.step_error(
                        "arithmetic requires a supported signed int32 comparison or equality goal",
                    ));
                }
                // A `uint32` order over a plain variable is decided from the
                // operands' signed intervals, which owe no definedness; the
                // useful failure is then the premises, not an operation.
                if machine_operation && !(unsigned_order && unsigned_order_names_a_variable(goal)) {
                    if premises.is_empty() {
                        return Err(self.step_error(format!(
                            "arithmetic cannot establish that every int32 operation in the current goal is defined without overflow from the goal alone; {BARE_ARITHMETIC_HINT}"
                        )));
                    }
                    return Err(self.step_error(
                        "arithmetic cannot establish that every int32 operation in the current goal is defined without overflow from exactly the listed premises",
                    ));
                }
            }
            if premises.is_empty() {
                return Err(self.step_error(format!(
                    "current goal does not follow by arithmetic alone; {BARE_ARITHMETIC_HINT}"
                )));
            }
            if premises
                .iter()
                .all(crate::surface::checking::signed_arithmetic_premise_supported)
            {
                return Err(self.step_error(
                    "current goal does not follow from exactly the listed arithmetic premises (exactly the listed premises were insufficient)",
                ));
            }
        }
        if premises.is_empty() {
            return Err(self.step_error(format!(
                "arithmetic could not construct an ordinary arithmetic proof from the goal alone; {BARE_ARITHMETIC_HINT}"
            )));
        }
        Err(self.step_error(
            "arithmetic could not construct an ordinary arithmetic proof from exactly the listed premises",
        ))
    }

    pub(in crate::surface::proof) fn lower_integer_surface_proposition(
        &self,
        surface: &SyntaxProposition,
        description: &str,
    ) -> Result<Proposition, ClickError> {
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                let mut names = BTreeSet::new();
                collect_click_proposition_referenced_names(surface, &mut names);
                let mut integer_values = context.theorem_context.integer_values.clone();
                for name in &names {
                    crate::instrumentation::record_deterministic_work(1);
                    if let Some(value) = self.state().locals().integer_values.get(name) {
                        integer_values = integer_values.with_inserted(name.clone(), value.clone());
                    }
                }
                let promoted = self.proposition_obligation().map_or_else(
                    || surface.clone(),
                    |goal| {
                        crate::surface::proof::surface_lowering::promote_integer_comparison(
                            surface,
                            &integer_values,
                            &goal.surface_bindings,
                        )
                    },
                );
                if let Ok(proposition) =
                    crate::surface::lower_integer_arithmetic_proposition(&promoted, &integer_values)
                {
                    return Ok(proposition);
                }
                // Read the written observations directly: a recorded native
                // alias no longer identifies their signed or unsigned type.
                // The Integer-only path above remains independent of unrelated
                // theorem state.
                self.lower_surface_proposition(&promoted, description)
            }
            _ => self.lower_surface_proposition(surface, description),
        }
    }

    /// The value that a scoped introduction hides under a written name.
    fn intro_outer_surface_value(&self, name: &str) -> Option<SyntaxTerm> {
        if let Some(value) = self.local_binding(name) {
            return Some(value.clone());
        }
        let argument = match self.context.as_ref() {
            ProofContext::Pure(context) => {
                return context
                    .theorem_context
                    .values
                    .get(name)
                    .cloned()
                    .map(ProgramExpression::value)
                    .map(SyntaxTerm::ProgramExpression)
                    .or_else(|| {
                        let mut binding = context
                            .theorem_context
                            .declaration_bindings
                            .get(name)?
                            .clone();
                        if let SyntaxTerm::AlgebraicVariable { name, .. } = &mut binding {
                            // Keep the declaration's binder index. Its source
                            // spelling would select the new algebraic local.
                            *name = SurfaceBinder::fresh();
                        }
                        Some(binding)
                    });
            }
            ProofContext::FixedState(context) => {
                if let Some(value) = context.fixed_state.state.locals().get(name) {
                    return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        value.native().as_ref().clone(),
                    )));
                }
                context
                    .parameter_binding
                    .parameters
                    .iter()
                    .zip(context.parameter_binding.arguments)
                    .find(|(parameter, _)| parameter.name() == name)
                    .map(|(_, argument)| argument.clone())
            }
            ProofContext::Execution(context) => {
                if let Some(value) = self
                    .execution()
                    .and_then(|execution| execution.core.state.locals().get(name))
                {
                    return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        value.native().as_ref().clone(),
                    )));
                }
                context
                    .parsed_function
                    .parameters()
                    .iter()
                    .zip(context.arguments)
                    .find(|(parameter, _)| parameter.name() == name)
                    .map(|(_, argument)| argument.clone())
            }
        };
        argument.map(SyntaxTerm::ProgramExpression)
    }

    /// Keep a hidden value and its older aliases in the same sorts they
    /// had before the introduction, even if the new binder has another sort.
    fn retain_intro_outer_bindings(
        &self,
        name: &str,
        locals: &mut ProofLocals,
        surface_bindings: &mut PersistentBinderMap<SyntaxTerm>,
    ) {
        let algebraic = locals.algebraic_values.get(name).cloned();
        let mut integer = locals.integer_values.get(name).cloned();
        let surface = if algebraic.is_none() && integer.is_none() {
            surface_bindings
                .get(name)
                .cloned()
                .or_else(|| self.intro_outer_surface_value(name))
        } else {
            None
        };
        if algebraic.is_none()
            && integer.is_none()
            && surface.is_none()
            && let ProofContext::Pure(context) = self.context.as_ref()
        {
            integer = context.theorem_context.integer_values.get(name).cloned();
        }
        if surface.is_none() && integer.is_none() && algebraic.is_none() {
            return;
        }
        let mut aliases = vec![format!("outer.{name}")];
        while let Some(alias) = aliases.last()
            && (surface_bindings.contains_key(alias)
                || locals.integer_values.contains_key(alias)
                || locals.algebraic_values.contains_key(alias))
        {
            aliases.push(format!("outer.{alias}"));
        }
        shift_intro_outer_bindings(surface_bindings, &aliases, surface);
        surface_bindings.remove(name);
        let mut integers = locals.integer_values.without_key(name);
        shift_intro_outer_bindings(&mut integers, &aliases, integer);
        locals.set_integer_values(integers);
        let mut algebraics = locals.algebraic_values.without_key(name);
        shift_intro_outer_bindings(&mut algebraics, &aliases, algebraic);
        locals.set_algebraic_values(algebraics);
        locals.set_values(locals.values.without_key(name));
    }

    /// The focused universal goal with its binder respelled `name`, for
    /// a named introduction. Keep free occurrences of the chosen name
    /// bound to the previous value through its outer alias.
    fn universal_goal_renamed_for_intro(
        &self,
        name: &SurfaceBinder,
        spelled: Option<&SyntaxProposition>,
    ) -> Result<SyntaxProposition, ClickError> {
        if !matches!(self.goal(), Some(Proposition::ForAll { .. })) {
            return Err(self.step_error(format!(
                "use `intro({name}) {{ ... }}` for a `forall` goal. To introduce an implication premise, write `intro() {{ ... }}`"
            )));
        }
        // A range quantifier keeps its variable in the lambda:
        // `(lo..hi).all(|k| { ... })`. The goal is raised from the kernel
        // goal's retained binder names and range records.
        let (binder, body, c_typed) = match spelled {
            Some(SyntaxProposition::ForAll {
                click_type,
                name: binder,
                body,
                ..
            }) => (binder, body, matches!(click_type, ClickType::Program(_))),
            Some(SyntaxProposition::RangeAll { item, body, .. }) => (item, body, false),
            _ => {
                return Err(self.step_error(format!(
                    "`intro({name}) {{ ... }}` requires a goal written as `forall (x: T) {{ ... }}` or `(lo..hi).all(|x| {{ ... }})`. Use `intro() {{ ... }}` to keep the quantifier's name"
                )));
            }
        };
        // Generated identities denote one introduction, rather than a source
        // spelling that can shadow another value under an `outer.` alias.
        if matches!(name, SurfaceBinder::Generated(_)) {
            let locals = self.state.locals();
            let bound = locals.values.get(name).is_some()
                || locals.integer_values.get(name).is_some()
                || locals.algebraic_values.get(name).is_some()
                || self
                    .proposition_obligation()
                    .is_some_and(|goal| goal.surface_bindings.get(name).is_some());
            if bound {
                return Err(self.step_error(format!(
                    "`{name}` is already introduced here; use a fresh generated binder identity"
                )));
            }
        }
        let mut shadowing = BTreeMap::new();
        if let Some(name) = name.written() {
            let mut referenced = BinderSet::new();
            crate::surface::lowering::collect_click_proposition_referenced_binders(
                spelled.expect("matched above"),
                &mut referenced,
            );
            for reference in referenced {
                let Some(written) = reference.written() else {
                    continue;
                };
                let mut base = written;
                while let Some(outer) = base.strip_prefix("outer.") {
                    base = outer;
                }
                if base == name {
                    shadowing.insert(
                        reference.clone(),
                        SyntaxTerm::Binding(format!("outer.{written}")),
                    );
                }
            }
        }
        let range_bounds = match spelled {
            Some(SyntaxProposition::RangeAll { start, end, .. }) => Some((
                crate::surface::lowering::substitute_contract_expression(start, &shadowing)
                    .map_err(|message| self.step_error(message))?,
                crate::surface::lowering::substitute_contract_expression(end, &shadowing)
                    .map_err(|message| self.step_error(message))?,
            )),
            _ => None,
        };
        if binder != name {
            let replacement = match (c_typed, name.written()) {
                (true, Some(name)) => {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
                }
                _ => name.reference(),
            };
            shadowing.insert(binder.clone(), replacement);
        } else {
            // A range endpoint can use the outer spelling of its own binder.
            shadowing.remove(binder);
        }
        let body = crate::surface::lowering::substitute_click_proposition(body, &shadowing)
            .map_err(|message| self.step_error(message))?;
        Ok(match spelled {
            Some(SyntaxProposition::RangeAll { .. }) => {
                let (start, end) = range_bounds.expect("matched range bounds");
                SyntaxProposition::RangeAll {
                    start,
                    end,
                    item: name.clone(),
                    written_item: None,
                    body: Box::new(body),
                }
            }
            Some(SyntaxProposition::ForAll { click_type, .. }) => SyntaxProposition::ForAll {
                click_type: click_type.clone(),
                name: name.clone(),
                written_name: None,
                body: Box::new(body),
            },
            _ => unreachable!("matched as a quantifier above"),
        })
    }

    /// Return a replay binder only when a plain `intro()` needs an explicit
    /// generated name. An explicit rename already carries its own evidence.
    // Preserve the rule/dispatcher frame boundary described above; `intro`
    // owns several by-value proposition variants.
    #[inline(never)]
    pub(super) fn apply_intro(
        &self,
        rename: Option<SurfaceBinder>,
    ) -> Result<(KernelProofHandle, Option<SurfaceBinder>), ClickError> {
        // A written universal already names the variable to introduce.
        // Only a rename, a shadowed/generated name or a generic type needs
        // the binder's structural form. Never consult the message text to
        // choose a binding.
        let shadows = |name: &SurfaceBinder| {
            name.written().is_some_and(|written| {
                self.proposition_obligation().is_some_and(|goal| goal.surface_bindings.contains_key(name))
                    || self.state.locals().integer_values.contains_key(name)
                    || self.state.locals().algebraic_values.contains_key(name)
                    || matches!(self.context.as_ref(), ProofContext::Pure(context) if context.theorem_context.integer_values.contains_key(name))
                    || self.intro_outer_surface_value(written).is_some()
            })
        };
        let origin = self.proposition_obligation().and_then(|goal| {
            let Proposition::ForAll {
                sort,
                name: written,
                ..
            } = goal.proposition()
            else {
                return None;
            };
            if rename.is_none()
                && !matches!(sort, crate::kernel::Sort::Algebraic(_))
                && let Some(LoweringIntroduction::WrittenUniversal { name, .. }) =
                    goal.introductions.head()
                && name.named().is_some_and(|written| written != "result")
                && name.named() == written.as_str()
                && !shadows(&SurfaceBinder::from(name))
            {
                return None;
            }
            self.structural_proposition_candidate(goal.proposition())
        });
        let binder_origin = origin.as_ref();
        let inherited_name = if rename.is_none() {
            match binder_origin {
                Some(SyntaxProposition::ForAll {
                    name, written_name, ..
                })
                | Some(SyntaxProposition::RangeAll {
                    item: name,
                    written_item: written_name,
                    ..
                }) => {
                    if matches!(name, SurfaceBinder::Generated(_))
                        && written_name
                            .as_deref()
                            .is_none_or(|written| written == "result")
                    {
                        // An unnamed variable needs an identity on replay.
                        // The reserved spelling `result` names the function result.
                        Some(name.clone())
                    } else if let Some(written) = written_name {
                        // A capture-avoiding substitution may have freshened this
                        // binder while preserving the name the author wrote.
                        Some(SurfaceBinder::from(written))
                    } else {
                        shadows(name).then(|| name.clone())
                    }
                }
                _ => None,
            }
        } else {
            None
        };
        let surface_name = rename.as_ref().or(inherited_name.as_ref());
        let renamed_surface = surface_name
            .map(|name| self.universal_goal_renamed_for_intro(name, binder_origin))
            .transpose()?;
        let mut locals = self.state.locals().clone();
        let mut shadowed = false;
        let mut integer_binding = None;
        let mut machine_binding = None;
        let mut algebraic_binding = None;
        let state = self
            .state
            .apply_intro(|current, introduction, introduced| {
                let mut surface_bindings = current.surface_bindings.clone();
                let mut introduced_antecedents = current.introduced_antecedents;
                let renamed_recorded = match (surface_name, current.introductions.head()) {
                    (
                        Some(name),
                        Some(LoweringIntroduction::WrittenUniversal {
                            variable,
                            pointer,
                            integer,
                            range,
                            ..
                        }),
                    ) => Some(LoweringIntroduction::WrittenUniversal {
                        name: name.into(),
                        variable: *variable,
                        pointer: *pointer,
                        integer: *integer,
                        range: *range,
                    }),
                    _ => None,
                };
                let recorded = renamed_recorded
                    .as_ref()
                    .or_else(|| current.introductions.head());
                let current_surface = renamed_surface
                    .as_ref()
                    .or(current.surface.as_deref());
                let naming_goal = renamed_surface.as_ref().or(binder_origin);
                // Intro freshens the kernel variable. Keep the source
                // binder's distinction between a program T and a logical T.
                let mut bind_algebraic = |name: SurfaceBinder, variable, ty: &crate::kernel::AlgebraicType| {
                    if matches!(
                        naming_goal.or(current_surface),
                        Some(SyntaxProposition::ForAll {
                            click_type: ClickType::Program(InterfaceType::Parameter(_)),
                            ..
                        })
                    ) {
                        SyntaxTerm::ProgramExpression(ProgramExpression::value(
                            crate::surface::program_parameter_variable(ty.clone(), variable),
                        ))
                    } else {
                        algebraic_binding = Some((name.clone(), variable, ty.clone()));
                        name.reference()
                    }
                };
                let introduced_name = match (&introduction, recorded, naming_goal) {
                    (
                        PropositionIntroduction::Universal { .. },
                        Some(LoweringIntroduction::WrittenUniversal { name, .. }),
                        _,
                    ) => Some(SurfaceBinder::from(name)),
                    (
                        PropositionIntroduction::Universal { .. },
                        _,
                        Some(SyntaxProposition::ForAll {
                            name, written_name, ..
                        }),
                    ) => Some(
                        written_name
                            .as_ref()
                            .map_or_else(|| SurfaceBinder::from(name), SurfaceBinder::from),
                    ),
                    (
                        PropositionIntroduction::Universal { .. },
                        None,
                        Some(SyntaxProposition::RangeAll {
                            item, written_item, ..
                        }),
                    ) => Some(
                        written_item
                            .as_ref()
                            .map_or_else(|| item.clone(), SurfaceBinder::from),
                    ),
                    _ => None,
                };
                let bound_name = introduced_name.clone();
                if let Some(name) = introduced_name {
                    if let PropositionIntroduction::Universal { variable, .. } = &introduction
                        && let Some(Proposition::ForAll { sort, .. }) = self.goal()
                        && let Some(ty) = sort.machine_integer_type()
                    {
                        let value = ty.symbolic_value(*variable);
                        if crate::kernel::program_narrow_integer_range(&value).is_some() {
                            machine_binding = Some((name.clone(), *variable, value));
                        }
                    }
                    if let Some(name) = name.written() {
                        self.retain_intro_outer_bindings(name, &mut locals, &mut surface_bindings);
                        shadowed = true;
                    }
                }
                // Where lowering recorded no head chain, the introduced name
                // is bound from the raised goal's binder and the kernel
                // binder's sort; the written copy only keeps message text.
                let raised_range = matches!(naming_goal, Some(SyntaxProposition::RangeAll { .. }));
                if recorded.is_none()
                    && let PropositionIntroduction::Universal {
                        variable, algebraic, ..
                    } = &introduction
                    && let Some(name) = bound_name.as_ref()
                    && !(raised_range && algebraic.is_some())
                {
                    let variable = *variable;
                    if let Some(algebraic_type) = algebraic {
                        let value = bind_algebraic(name.clone(), variable, algebraic_type);
                        surface_bindings = surface_bindings.with_inserted(name.clone(), value);
                    } else if !raised_range
                        && matches!(
                            self.goal(),
                            Some(Proposition::ForAll {
                                sort: crate::kernel::Sort::Integer,
                                ..
                            })
                        )
                    {
                        integer_binding = Some((name.kernel_name(), variable));
                    } else {
                        surface_bindings = surface_bindings.with_inserted(
                            name.clone(),
                            SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                match self.proposition_goal("`intro` requires a proposition goal").expect("intro checked its goal") {
                                    Proposition::ForAll { sort, .. } if sort.machine_integer_type().is_some() => sort.machine_integer_type().unwrap().symbolic_value(variable),
                                    _ => MachineIntegerType::Int32.symbolic_value(variable),
                                },
                            )),
                        );
                    }
                }
                let surface = match (recorded, introduction, current_surface) {
                    // Lowering inserts implications that guard a body with a
                    // path fact it established or with a load obligation the
                    // state did not discharge. Neither has a Surface
                    // connective, so the written goal stays focused while
                    // `intro` exposes one such kernel implication.
                    (
                        Some(
                            LoweringIntroduction::PathFactGuard
                            | LoweringIntroduction::ObligationGuard,
                        ),
                        PropositionIntroduction::Implication,
                        Some(surface),
                    ) => Some(Arc::new(surface.clone())),
                    // A written implication consumes the written connective;
                    // the written consequent stays as the goal's text for
                    // messages, and the antecedent is counted for `finish()`.
                    (
                        Some(LoweringIntroduction::WrittenImplication),
                        PropositionIntroduction::Implication,
                        Some(surface),
                    ) => match written_implication_consequent(surface) {
                        Some(WrittenAntecedent::Implication { consequent, .. }) => {
                            // The kernel hypothesis and the scope's binder
                            // names are sufficient. A citation can raise the
                            // selected hypothesis where it is used.
                            if introduced.is_some() {
                                introduced_antecedents += 1;
                            }
                            Some(Arc::new(consequent))
                        }
                        // A range quantifier writes no implication of its
                        // own: its kernel form is the binder followed by the
                        // range guard, whose consequent is the written body.
                        Some(WrittenAntecedent::RangeGuard { body }) => Some(Arc::new(body)),
                        None => Some(Arc::new(surface.clone())),
                    },
                    (
                        Some(LoweringIntroduction::WrittenUniversal {
                            name,
                            pointer,
                            integer,
                            ..
                        }),
                        PropositionIntroduction::Universal {
                            variable,
                            pointer: introduced_pointer,
                            object_class,
                            algebraic,
                        },
                        surface,
                    ) => {
                        if *integer {
                            integer_binding = Some((name.clone(), variable));
                        } else if let Some(ref algebraic_type) = algebraic {
                            let value = bind_algebraic(SurfaceBinder::from(name), variable, algebraic_type);
                            surface_bindings = surface_bindings.with_inserted(name.clone(), value);
                        } else {
                            let value = match (pointer, introduced_pointer) {
                                (true, Some(interface_type)) => {
                                    ProgramValue::typed_pointer(Address::symbolic(variable), interface_type).with_pointer_object_class(object_class)
                                }
                                _ => match self.proposition_goal("`intro` requires a proposition goal").expect("intro checked its goal") {
                                    Proposition::ForAll { sort, .. } if sort.machine_integer_type().is_some() => sort.machine_integer_type().unwrap().symbolic_value(variable),
                                    _ => MachineIntegerType::Int32.symbolic_value(variable),
                                },
                            };
                            surface_bindings = surface_bindings.with_inserted(
                                name.clone(),
                                SyntaxTerm::ProgramExpression(ProgramExpression::value(value)),
                            );
                        }
                        surface.and_then(written_universal_body).map(Arc::new)
                    }
                    // No lowering head chain was recorded for this goal, so
                    // refine the written form structurally, as before.
                    (None, PropositionIntroduction::Implication, Some(surface)) => {
                        surface_implication_parts(surface)
                            .map(|(_, consequent)| Arc::new(consequent))
                            .or_else(|| Some(Arc::new(surface.clone())))
                    }
                    (
                        None,
                        PropositionIntroduction::Universal { .. },
                        Some(SyntaxProposition::ForAll { body, .. }),
                    ) => Some(Arc::new(body.as_ref().clone())),
                    // A range quantifier stated where no lowering head chain
                    // was recorded (a `have` at an execution frontier) names
                    // its variable like a written `forall`. Its range guard
                    // is the next introduction, so the remaining written goal
                    // is that guard implying the body, which the
                    // implication arm above then refines to the body.
                    (
                        None,
                        PropositionIntroduction::Universal {
                            algebraic: None,
                            ..
                        },
                        Some(SyntaxProposition::RangeAll {
                            start,
                            end,
                            item,
                            body,
                            ..
                        }),
                    ) => {
                        let bound = item.reference();
                        let guard = SyntaxProposition::And(
                            Box::new(SyntaxProposition::Comparison {
                                left: start.clone(),
                                operator: ComparisonOperator::LessEqual,
                                right: bound.clone(),
                            }),
                            Box::new(SyntaxProposition::Comparison {
                                left: bound,
                                operator: ComparisonOperator::LessThan,
                                right: end.clone(),
                            }),
                        );
                        Some(Arc::new(SyntaxProposition::Implies(
                            Box::new(guard),
                            body.clone(),
                        )))
                    }
                    _ => None,
                };
                PropositionPresentation {
                    surface,
                    surface_bindings,
                    introductions: current.introductions.advanced(),
                    introduced_antecedents,
                    both_children: None,
                    loop_entry: None,
                    witness_refinement_kernel: current.witness_refinement_kernel.clone(),
                    generated_surface: current.generated_surface,
                }
            })
            .map_err(|error| match error {
                PropositionCloseError::NotProposition => {
                    self.step_error("`intro` requires a proposition goal")
                }
                PropositionCloseError::ExpectedIntroduction(goal) => self.step_error(format!(
                    "`intro` requires an implication or universal goal, got {}",
                    describe_known_goal(&goal)
                )),
                PropositionCloseError::IntegerFresheningExhausted => {
                    self.step_error("`intro` requires a fresh Integer binder variable")
                }
                PropositionCloseError::UniversalWitnessFresheningExhausted => self.step_error(
                    "`intro` requires a fresh witness identity for the universal's bound variable, and this proof has used every one the reserved witness range holds",
                ),
                _ => unreachable!("kernel returned an unrelated intro error"),
            })?;
        let replay_binder =
            inherited_name.filter(|name| matches!(name, SurfaceBinder::Generated(_)));
        if !shadowed
            && algebraic_binding.is_none()
            && integer_binding.is_none()
            && machine_binding.is_none()
        {
            return Ok((state, replay_binder));
        }
        if let Some((name, variable, algebraic_type)) = algebraic_binding {
            locals.set_algebraic_values(locals.algebraic_values.with_inserted(
                name,
                crate::kernel::SpecAlgebraicExpression {
                    algebraic_type,
                    node: crate::kernel::SpecAlgebraicExpressionNode::Variable(variable),
                },
            ));
        } else if let Some((name, variable)) = integer_binding {
            locals.set_integer_values(locals.integer_values.with_inserted(
                name,
                crate::kernel::SpecIntegerExpression::Term(
                    crate::kernel::IntegerTerm::var(variable).into(),
                ),
            ));
        }
        // The kernel's type bounds are born with the introduced name. Record
        // their spellings with this bounded delta, without searching ambient
        // facts or asking individual premise consumers to recover the name.
        if let Some((name, variable, value)) = machine_binding {
            let _name_scope = super::super::surface_synthesis::folds::Binding::enter(
                (
                    super::super::surface_synthesis::folds::BinderCarrier::Program,
                    variable,
                ),
                name.clone(),
                Some(value.program_type()),
            );
            let names = BTreeMap::new();
            let source_state = ExecutionState::new();
            for fact in state.state().added_facts() {
                let surface = super::super::surface_synthesis::synthesize_surface_proposition_with_bound_variable_names(
                    fact, ParameterBinding::default(), &source_state, &names,
                ).ok_or_else(|| self.step_error("an introduced type bound has no Surface form"))?;
                locals
                    .surface_facts
                    .record_lowering(&surface, fact)
                    .map_err(|error| {
                        self.step_error(format!("could not record introduced type bound: {error}"))
                    })?;
            }
        }
        Ok((state.with_locals(locals), replay_binder))
    }

    #[inline(never)]
    fn apply_induct(
        &self,
        parameter: &str,
        hypothesis: &str,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            return Err(self.step_error("`induct` requires a pure theorem proof"));
        };
        let Some(setup) = context.induction_setup.as_ref() else {
            return Err(self.step_error("`induct` is not active for this pure theorem"));
        };
        if parameter != setup.parameter || hypothesis != setup.hypothesis {
            return Err(self.step_error("induction step does not match the theorem setup"));
        }
        let expected_goal =
            self.lower_surface_proposition(&setup.surface_goal, "induction theorem goal")?;
        if self.goal() != Some(&expected_goal) {
            return Err(self.step_error("`induct` requires the original theorem goal"));
        }
        if setup.structural_parameters.is_some() {
            if self.state().locals().induction_active {
                return Err(self.step_error("induction hypothesis was already introduced"));
            }
            let value = setup
                .structural_root
                .as_ref()
                .expect("checked structural parameter");
            if value.algebraic_type.is_rigid() {
                return Err(self.step_error("structural induction requires a datatype; this is a Click library primitive type with no constructors"));
            }
            let mut locals = self.state().locals().clone();
            locals.induction_active = true;
            return Ok(self.checked_fact_transition(
                locals,
                self.facts().clone(),
                false,
                Vec::new(),
                Vec::new(),
            ));
        }
        match context.theorem_context.values.get(parameter) {
            Some(ProgramValue::Int32(current)) => {
                let nonnegative = Proposition::condition_is(
                    StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::GreaterEqual,
                        [
                            current.operand_view(),
                            MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(
                                0,
                            )),
                        ],
                    ),
                    true,
                );
                let domain = ProofObligation::verification_condition(nonnegative);
                if !self.facts().contains(domain.proposition())
                    && !self
                        .facts()
                        .has_nonnegative_induction_domain(current.operand_view())
                {
                    return Err(self.step_error(format!(
                        "`induct({parameter})` requires a proof that `{parameter}` is nonnegative"
                    )).with_unresolved_requirement(&domain));
                }
            }
            // Every native unsigned value is in the well-founded domain.
            Some(ProgramValue::UInt64(_)) => {}
            _ => return Err(self.step_error("induction parameter must have type int32 or uint64")),
        }
        let quantified = super::super::pure_theorems::pure_induction_hypothesis(
            setup,
            context.theorem_context,
            context.spec_definitions,
        )?;
        if self.facts().contains(&quantified) {
            return Err(self.step_error("induction hypothesis was already introduced"));
        }
        let facts = self.facts().with_kernel_checked_fact(quantified.clone());
        Ok(self.checked_fact_transition(
            self.state().locals().clone(),
            facts,
            false,
            vec![quantified.clone()],
            vec![quantified],
        ))
    }

    #[inline(never)]
    fn apply_induction(
        &self,
        hypothesis: &str,
        arguments: &[SyntaxTerm],
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            return Err(self.step_error("induction application requires a pure theorem proof"));
        };
        if context
            .induction_setup
            .as_ref()
            .is_some_and(|setup| setup.structural_parameters.is_some())
        {
            return self.apply_structural_induction_hypothesis(hypothesis, arguments);
        }
        let Some(setup) = context.induction_setup.as_ref() else {
            return Err(self.step_error("induction hypothesis is not active"));
        };
        if hypothesis != setup.hypothesis {
            return Err(self.step_error(format!("unknown induction hypothesis `{hypothesis}`")));
        }
        // Measure induction quantifies one scalar variable: its hypothesis
        // holds every other theorem parameter at its current value.
        let [argument] = arguments else {
            return Err(self.step_error(format!(
                "induction hypothesis `{hypothesis}` expects one argument"
            )));
        };
        let state = ExecutionState::at_point(&context.theorem_context.point);
        let mut active_functions = BTreeSet::new();
        let value = evaluate_contract_expression_with_environment(
            &context.theorem_context.values,
            &context.theorem_context.array_refs,
            &state,
            &state,
            None,
            self.facts().assumptions(),
            argument,
            context.spec_definitions,
            &RecordedStates::new(),
            &mut active_functions,
        )
        .map_err(|message| {
            self.step_error(format!("could not evaluate induction argument: {message}"))
        })?;
        if !matches!(
            (
                context.theorem_context.values.get(&setup.parameter),
                value.written_machine()
            ),
            (
                Some(ProgramValue::Int32(_)),
                Some((MachineIntegerType::Int32, _))
            ) | (
                Some(ProgramValue::UInt64(_)),
                Some((MachineIntegerType::UInt64, _))
            )
        ) {
            return Err(self.step_error("induction argument must have the measure's type"));
        }
        // The hypothesis is the theorem's own statement at the smaller
        // argument: its requirements are lowered with the measure bound to
        // that argument's value, every other parameter to its own. The
        // written instance spells a premise for diagnostics only.
        let theorem = &context.theorem_context;
        let mut values = theorem.values.clone();
        values.insert_retained(setup.parameter.clone(), value.clone());
        let lower_bound = |proposition: &SyntaxProposition| {
            super::super::pure_theorems::lower_pure_theorem_proposition_recording_introductions(
                context.claim_label.printed(),
                proposition,
                self.facts().assumptions(),
                ContractEnvironment::new(&values, &theorem.array_refs)
                    .with_click_parameter_types(&theorem.native_parameter_types),
                self.local_algebraic_values(),
                &theorem.integer_values,
                &PersistentBinderMap::default(),
                &theorem.point,
                context.spec_definitions,
            )
            .map(|(proposition, _)| proposition)
            .map_err(|message| {
                self.step_error(format!("could not lower induction premise: {message}"))
            })
        };
        let written_instance = |requirement: &SyntaxProposition| {
            substitute_click_proposition(
                requirement,
                &BTreeMap::from([(setup.parameter.clone(), argument.clone())]),
            )
            .map_err(ClickError::new)
        };
        let decreases = super::super::pure_theorems::induction_decrease_premises(setup, argument);
        let requirements = super::super::pure_theorems::induction_requirement_conjuncts(setup);
        let mut explicit_premises = Vec::with_capacity(decreases.len() + requirements.len());
        let premises = decreases
            .iter()
            .map(|premise| (premise, false))
            .chain(requirements.iter().map(|requirement| (requirement, true)));
        for (premise, bound) in premises {
            let lower = |proposition: &SyntaxProposition| {
                if bound {
                    lower_bound(proposition)
                } else {
                    self.lower_cited_surface_proposition(proposition, "induction premise")
                }
            };
            let lowered = lower(premise)?;
            if matches!(
                crate::surface::checking::normalize_proposition(&lowered),
                crate::surface::checking::NormalizedProposition::True
            ) {
                continue;
            }
            let cited = if crate::kernel::proof::fact_reasoning::order_claim_forms(&lowered)
                .iter()
                .chain(std::iter::once(&lowered))
                .any(|form| self.facts().contains(form))
            {
                lowered
            } else {
                // Native arithmetic can be stated using its Integer
                // observations: respell the comparison as written and lower
                // it the same way.
                let observed =
                    super::super::smart_closures::observed_native_arithmetic(&lowered, premise);
                let cited = lower(&observed)?;
                if !self.facts().contains(&cited) {
                    let spelled = if bound {
                        written_instance(&observed)?
                    } else {
                        observed
                    };
                    return Err(self.step_error(format!(
                        "induction hypothesis `{hypothesis}` found no available fact for premise `{}`",
                        crate::surface::diagnostics::describe_click_proposition(&spelled),
                    ))
                    .with_spelled_requirement(cited, spelled, format!("induction hypothesis `{hypothesis}` premise")));
                }
                cited
            };
            crate::surface::proof::theorem_application::cite_range_span_guards(
                &cited,
                &mut explicit_premises,
                |guard| self.facts().exact_available_across_effects(guard, &[]),
            );
            if !explicit_premises.contains(&cited) {
                explicit_premises.push(cited);
            }
        }
        let quantified = super::super::pure_theorems::pure_induction_hypothesis(
            setup,
            context.theorem_context,
            context.spec_definitions,
        )?;
        self.state
            .apply_induction_instance(
                quantified,
                crate::kernel::proof::fact_reasoning::InstanceArgument::Machine(value.into()),
                &explicit_premises,
            )
            .map(|state| {
                // `apply_induction_instance` has performed the complete kernel
                // premise/order/conclusion check. Publish its exact fact
                // delta through the same Proof transition used by ordinary
                // quantified instantiation.
                let added_facts = state.state().checked_facts().to_vec();
                let mut facts = self.facts().clone();
                for fact in &added_facts {
                    facts = facts.with_kernel_checked_fact(fact.clone());
                }
                self.checked_fact_transition(
                    self.state().locals().clone(),
                    facts,
                    false,
                    added_facts.clone(),
                    added_facts,
                )
            })
            .map_err(|error| match error {
                PropositionCloseError::NotProposition => {
                    self.step_error("induction application requires a proposition goal")
                }
                PropositionCloseError::InductionPremiseUnavailable(premise) => {
                    self.step_error(format!(
                        "induction premise is not exactly available: {}",
                        self.render_diagnostic_proposition(&premise)
                    ))
                }
                PropositionCloseError::InstantiateQuantifiedUnavailable => {
                    self.step_error("induction hypothesis is not exactly available")
                }
                PropositionCloseError::InstantiateInvalid(error) => {
                    use crate::kernel::proof::fact_reasoning::ForallInstantiationError;
                    let obligation = match &error {
                        ForallInstantiationError::MissingGuard(guard) => {
                            Some(ProofObligation::verification_condition(guard.clone()))
                        }
                        _ => None,
                    };
                    let error = self.step_error(format!(
                        "`apply` of the induction hypothesis failed: {}",
                        crate::surface::proof::format_forall_instantiation_error(
                            error,
                            &|missing| self.render_diagnostic_proposition(missing),
                        )
                    ));
                    match obligation {
                        Some(obligation) => error.with_unresolved_requirement(&obligation),
                        None => error,
                    }
                }
                _ => unreachable!("kernel returned an unrelated induction error"),
            })
    }

    fn apply_structural_induction_hypothesis(
        &self,
        hypothesis: &str,
        arguments: &[SyntaxTerm],
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let application = self.structural_induction_instance(hypothesis, arguments)?;
        let explicit_premises = &application.kernel_premises;
        if let Some((missing, surface)) = explicit_premises
            .iter()
            .zip(&application.surface_premises)
            .find(|(premise, _)| !self.facts().listed_premise_available(premise, &[], true))
        {
            return Err(self
                .step_error(format!(
                    "induction premise is not exactly available: {}",
                    self.render_diagnostic_proposition(missing)
                ))
                .with_spelled_requirement(
                    missing.clone(),
                    surface.clone(),
                    format!("induction hypothesis `{hypothesis}` premise"),
                ));
        }
        let instantiated = self
            .facts()
            .with_kernel_checked_fact(application.implication.clone());
        if !instantiated.contains(&application.conclusion)
            && !instantiated.contains_discharged_implication_consequent(&application.conclusion)
        {
            if let Some(guard) = explicit_premises
                .iter()
                .flat_map(crate::kernel::stated_loadable_span_guards)
                .find(|guard| !self.facts().listed_premise_available(guard, &[], true))
            {
                return Err(self
                    .step_error(format!(
                        "induction range needs an established span: {}",
                        self.render_diagnostic_proposition(&guard),
                    ))
                    .with_unresolved_requirement(&ProofObligation::verification_condition(guard)));
            }
            return Err(self.step_error("kernel rejected structural induction application"));
        }
        let added = (!self.facts().contains_top_level(&application.conclusion))
            .then(|| application.conclusion.clone())
            .into_iter()
            .collect::<Vec<_>>();
        let mut facts = instantiated;
        for fact in &added {
            facts = facts.with_kernel_checked_fact(fact.clone());
        }
        // Like scalar induction, this publishes the instance even when
        // the current goal is already known. Only a closer discharges it.
        Ok(self.checked_fact_transition(
            self.state().locals().clone(),
            facts,
            false,
            added.clone(),
            added,
        ))
    }

    // Preserve the rule/dispatcher frame boundary described above; instance
    // materialization is local to this rule.
    #[inline(never)]
    pub(super) fn apply_enumerate(&self) -> Result<KernelProofHandle, ClickError> {
        self.state.apply_enumerate().map_err(|error| match error {
            PropositionCloseError::NotProposition => {
                self.step_error("`enumerate` requires a proposition goal")
            }
            PropositionCloseError::ExpectedFiniteUniversal => {
                self.step_error("`enumerate` requires a universal goal with constant bounds")
            }
            PropositionCloseError::FiniteInstanceWorkExhausted => {
                self.step_error("`enumerate()` ran out of work before it formed every instance")
            }
            PropositionCloseError::MissingFiniteInstance(missing) => self
                .step_error(format!(
                    "`enumerate()` could not prove `{}`",
                    self.render_diagnostic_proposition(&missing)
                ))
                .with_unresolved_requirement(&ProofObligation::verification_condition(missing)),
            _ => unreachable!("kernel returned an unrelated enumerate error"),
        })
    }
}

fn trace_frontier(frontier: &ExecutionFrontier) -> String {
    if frontier.is_at_function_entry() {
        "function entry".into()
    } else if frontier.is_at_function_exit() {
        "function exit".into()
    } else if frontier.is_at_region_boundary() {
        "region boundary".into()
    } else {
        format!("C statement {}", frontier.next_statement_index + 1)
    }
}

fn trace_statement_head(statement: &ProgramStatement) -> String {
    if let ProgramStatement::Store { pointer, value }
    | ProgramStatement::TypedStore { pointer, value, .. } = statement
        && let ProgramExpression::Add(base, index) = pointer
    {
        return format!(
            "{}[{}] = {}",
            crate::surface::diagnostics::describe_program_expression(base),
            crate::surface::diagnostics::describe_program_expression(index),
            crate::surface::diagnostics::describe_program_expression(value),
        );
    }
    describe_statement_head(statement)
}

/// Prefer an exact parameter base for a trace. The general diagnostic range
/// printer accepts an offset from any parameter, which can turn a `visited`
/// view into `left[(v100002-v100000)..]` even though `visited` is available.
fn trace_resource_fact(
    fact: &ResourceFact,
    context: &ExecutionProofContext<'_>,
    reached: &ExecutionState,
) -> String {
    if let Some(range) = fact.memory_range() {
        for (parameter, argument) in context
            .parsed_function
            .parameters()
            .iter()
            .zip(context.arguments)
        {
            if let Some(base) = argument.pointer_literal()
                && base.address() == range.base()
            {
                return crate::surface::proof_diagnostics::render::render_resource_fact_diagnostic(
                    fact,
                    ParameterBinding::new(
                        std::slice::from_ref(parameter),
                        std::slice::from_ref(argument),
                    ),
                );
            }
        }
    }
    // The reached state's locals name what the step introduced, a call's
    // result temporary as `<region>.result` among them.
    let mut labels = crate::surface::proof_diagnostics::render::MemoryStateLabels::with_state(
        context.parameter_binding(),
        reached,
    );
    let mut text =
        crate::surface::proof_diagnostics::render::render_resource_fact_spelled(fact, &mut labels);
    text.push_str(&labels.trace_legend());
    text
}

fn describe_known_goal(goal: &Proposition) -> &'static str {
    match goal {
        Proposition::And(..) => "a conjunction",
        Proposition::Or(..) => "a disjunction",
        Proposition::Implies(..) => "an implication",
        Proposition::Not(..) => "a negation",
        Proposition::ForAll { .. } => "a universal proposition",
        Proposition::Exists { .. } => "an existential proposition",
        Proposition::MemoryLoadable { .. } => "a memory-viewability fact",
        Proposition::ConditionIs(..) => match goal.written_integer_comparison() {
            Some((crate::kernel::IntegerComparisonOperator::LessThan, _, _)) => {
                "an Integer less-than fact"
            }
            Some((crate::kernel::IntegerComparisonOperator::LessEqual, _, _)) => {
                "an Integer less-or-equal fact"
            }
            Some((crate::kernel::IntegerComparisonOperator::GreaterThan, _, _)) => {
                "an Integer greater-than fact"
            }
            Some((crate::kernel::IntegerComparisonOperator::GreaterEqual, _, _)) => {
                "an Integer greater-or-equal fact"
            }
            Some((crate::kernel::IntegerComparisonOperator::Equal, _, _)) => {
                "an Integer equality fact"
            }
            Some((crate::kernel::IntegerComparisonOperator::NotEqual, _, _)) => {
                "an Integer disequality fact"
            }
            None => "a condition fact",
        },
        Proposition::Equal(Term::Integer(_), Term::Integer(_)) => "an Integer equality fact",
        Proposition::Equal(..) => "an equality fact",
        _ => "a proposition fact",
    }
}

/// Recover one load's presentation from its accepted statement theorem.
/// Address evaluation is confined to the selected expression and supplies no
/// facts to checking. The produced value is read directly from the outcome.
fn trace_function_pointer_load(
    conclusion: &Proposition,
    assumptions: &crate::kernel::PureFactContext,
) -> Option<crate::surface::proof_trace::TraceLoad> {
    let Proposition::ProgramStatementVerifies {
        state,
        statement,
        outcome,
    } = conclusion
    else {
        return None;
    };
    let ProgramStatement::Assign {
        name,
        expression:
            ProgramExpression::TypedLoad {
                pointer,
                value_type: ProgramType::Pointer(interned!(ProgramType::Function(_))),
                ..
            },
        ..
    } = statement.as_ref()
    else {
        return None;
    };
    let StatementOutcome::Normal(after) = outcome else {
        return None;
    };
    let value = after.retained_scalar_local_value(name)?;
    let path = crate::kernel::evaluate_speprogram_expression_path(
        state,
        &crate::kernel::SpecExpression::ProgramExpression(pointer.as_ref().clone()),
        None,
        assumptions,
    )
    .ok()?;
    Some(crate::surface::proof_trace::TraceLoad {
        target: name.to_string(),
        value: value.into(),
        address: path.value.into(),
        memory: crate::kernel::intern_memory_ref(state.memory()),
    })
}

#[path = "../driver/steps.rs"]
mod driver;

/// How many dropped cached cells one traced step lists.
const TRACE_FORGOTTEN_CELL_LIMIT: usize = 4;
