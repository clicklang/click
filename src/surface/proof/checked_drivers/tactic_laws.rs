use super::*;
use crate::surface::proof::proof_object::ExecutionProofState;

/// `statement` with its next source operation, the one
/// `split_next_source_operation` takes first, replaced by `replacement`.
fn with_next_source_operation_replaced(
    statement: &ProgramStatement,
    replacement: ProgramStatement,
) -> ProgramStatement {
    match statement {
        ProgramStatement::Seq(statements) => ProgramStatement::Seq(statements.with_statement(
            0,
            Arc::new(with_next_source_operation_replaced(
                statements.first(),
                replacement,
            )),
        )),
        _ => replacement,
    }
}

/// Whether a loop tactic binds no clause beyond its own loop's.
fn nested_loop_clauses_bound(current_loop_clauses: &[StructuralClause]) -> bool {
    current_loop_clauses.len() == 1
}

pub(in crate::surface::proof) fn execute_frontier_local_loop(
    expansion_capture: Option<&mut ExpansionCapture>,
    loop_template: &StructuralClause,
    resolved_exit_interface: Option<&[ProofAssertion]>,
    proof_locals: &BinderMap<SyntaxTerm>,
    algebraic_scope: &PersistentBinderMap<crate::kernel::SpecAlgebraicExpression>,
    entry_facts: &PureFactStore,
    execution: &mut ExecutionProofState,
    proof_context: &ExecutionProofContext<'_>,
    available_pure_facts: &mut PureFactList,
    source_index: usize,
) -> Result<
    (
        StructuralClause,
        Vec<Proposition>,
        Option<(
            FinishingLoopGuard,
            crate::surface::proof::driver::branching::GuardTransfer,
        )>,
    ),
    ClickError,
> {
    let function_block = proof_context.function_block;
    let parsed_function = proof_context.parsed_function;
    let function_environment = proof_context.function_environment;
    let resource_environment = proof_context.resource_environment;
    let theorem_environment = proof_context.theorems.environment;
    let arguments = proof_context.arguments;
    let claim_label = proof_context.claim_label;
    let tactic_index = proof_context.tactic_index;

    crate::surface::proof::cursor_execution::enter_try_starting_with_region(
        execution,
        proof_context,
        "loop",
    )?;
    let state: &mut ExecutionState = &mut execution.core.state;

    if execution.core.frontier.is_at_function_exit() {
        return Err(ClickError::new(format!(
            "`{claim_label}` tactic {tactic_index}: `loop` requires the execution frontier to be at a loop, but execution has reached function exit"
        )).with_proof_refusal(ProofRefusal::Tactic).with_failed_tactic("loop"));
    }
    let statement_index = execution.core.frontier.next_statement_index;
    let source_region = proof_context.constants.source_layout.statement(statement_index).ok_or_else(|| {
        ClickError::new(format!(
            "`{claim_label}` tactic {tactic_index}: `loop` could not resolve region({statement_index})"
        )).with_kind(ClickErrorKind::Internal)
    })?;
    let SourceStatementKind::Loop { loop_index } = source_region.kind else {
        return Err(ClickError::new(format!(
            "`{claim_label}` tactic {tactic_index}: `loop` requires the execution frontier to be at a loop; current frontier is region({statement_index})"
        )).with_proof_refusal(ProofRefusal::Tactic).with_failed_tactic("loop"));
    };
    // Inside a loop's clauses and phases, `iter` is the iterator that loop
    // advances: each clause reads its own loop's.
    let scope_for = |index: usize| {
        let mut scope = proof_locals.clone();
        scope.extend(crate::surface::loop_iterator_bindings(
            function_block.signature(),
            index,
        ));
        scope
    };
    let loop_proof_locals = scope_for(loop_index);
    let _iterator_spelling = crate::surface::diagnostics::LoopPhaseSpelling::enter(loop_index);
    let proof_locals = &loop_proof_locals;
    if execution
        .presentation
        .frontier_loop_clauses
        .binds_loop(loop_index)
    {
        return Err(ClickError::new(format!(
            "`{claim_label}` tactic {tactic_index}: loop({loop_index}) already has a frontier-local proof on this execution path"
        )));
    }
    // The block with every frontier clause of this path bound. Binding is
    // a fold in order, so when the previous loop's block bound exactly the
    // clauses this path holds now (no nested clause of its own, and only its
    // clause pushed since), that block is this one, already checked.
    let function_with_prior_loops = execution
        .presentation
        .loop_annotation
        .as_deref()
        .filter(|cached| {
            !cached.bound_nested_clauses
                && cached.function_block == std::ptr::from_ref(function_block) as usize
                && execution
                    .presentation
                    .frontier_loop_clauses
                    .suffix_since(&cached.frontier_clauses)
                    .is_some_and(|added| added == [cached.bound_clause.clone()])
        })
        .map_or_else(
            || {
                function_block.with_bound_frontier_loop_clauses(
                    &execution.presentation.frontier_loop_clauses.to_vec(),
                )
            },
            |cached| cached.bound_function_block.clone(),
        );
    // The loop's clauses were written inside this frontier's proof scope: a
    // proof `match` arm's bindings, `let { ... } = unfold(...)` names, call-result
    // binders. The bound clause keeps its written spelling, which expansion
    // prints, and carries that scope, which every lowering of it resolves.
    // The clause is bound to its loop only here, so its ranges are typed in
    // that loop's scope here.
    let typed_clause = |clause: &StructuralClause, index: usize| {
        let mut clause = clause.bound_to_loop(index);
        clause.algebraic_scope = algebraic_scope.clone();
        crate::surface::lowering::elaborate_structural_clause_range_types(
            &mut clause,
            Some(&proof_context.constants.source_layout),
            parsed_function,
            proof_context.spec_definitions,
        );
        clause
    };
    let loop_template = &typed_clause(loop_template, loop_index);
    let scoped_template = loop_template.with_scope(proof_locals.clone());
    if scoped_template.reads_own_entry()
        && let Some(refusal) = execution
            .presentation
            .recorded_states
            .unavailable_point_refusal(&ProgramPointSelector::from(ProgramPointRef {
                region: CodeRegionRef::Loop(loop_index),
                kind: ProgramPointKind::Entry,
            }))
    {
        return Err(ClickError::new(format!(
            "`{claim_label}` tactic {tactic_index}: `loop` could not read its clauses: {refusal}"
        )));
    }
    let mut current_loop_clauses = vec![scoped_template.bound_to_loop(loop_index)];
    let mut nested_loop_clauses = Vec::new();
    for proof in [
        loop_template.initialize_proof(),
        loop_template.preserve_proof(),
    ]
    .into_iter()
    .flatten()
    {
        proof.collect_termination_loop_clauses(&mut nested_loop_clauses);
    }
    for (offset, clause) in nested_loop_clauses.into_iter().enumerate() {
        current_loop_clauses.push(
            typed_clause(clause, loop_index + offset + 1)
                .with_scope(scope_for(loop_index + offset + 1))
                .bound_to_loop(loop_index + offset + 1),
        );
    }
    let mut bound_function_block = function_with_prior_loops
        .with_frontier_loop_clause(&scoped_template, loop_index)
        .with_bound_frontier_loop_clauses(&current_loop_clauses[1..]);
    refuse_rebound_loop_labels(&bound_function_block, claim_label.printed(), tactic_index)?;
    // Each clause's check depends on it and the loop count alone, so the
    // clauses an earlier loop's check passed are not checked again.
    let loop_count = proof_context
        .constants
        .source_layout
        .loop_region_count(|| count_loop_regions(parsed_function));
    let function_name = bound_function_block.signature().name().to_string();
    bound_function_block.validate_structural_clauses(loop_count, |clause| {
        validate_region_proof_clause(&function_name, clause, loop_count)
    })?;

    let initial_state = execution.core.frontier.execution_start_state(state).clone();
    // Re-annotation of a frontier-local loop must carry the proof's original
    // entry facts. Current frontier facts may include body/post observations;
    // those are never allowed to establish an inherited resource frame.
    let entry_assumptions =
        assumptions_from_propositions(&*proof_context.constants.execution_start_facts);
    // The frame comes from the contract's checked entry transition, so it is
    // evaluated at the checked function-entry state rather than at the
    // frontier's start state: a proof that unfolds a consumed instance before
    // its first `step()` no longer owns that instance where the frontier
    // begins, and re-evaluating the transition there would fail on a proof
    // step that is none of the frame's business.
    // The proof's own layout of this function: built once for the claim,
    // with the whole-function indexes every loop reads.
    let source_layout = proof_context.constants.source_layout.clone();
    let frame_entry = Some(ResourceFrameEntry {
        assumptions: &entry_assumptions,
        checked_entry_state: proof_context.constants.function_entry_state.as_ref(),
    });
    // The previous loop's annotation of this function, when this loop's
    // block differs from that one's only by this loop's own clause: the
    // previous loop's clause is the one frontier clause bound since, this
    // loop binds no nested clause and no label, and every other input is the
    // one the previous annotation was made from.
    let named_arguments = proof_context
        .parameter_binding()
        .naming
        .map(|naming| &naming.arguments);
    let extendable = execution
        .presentation
        .loop_annotation
        .as_deref()
        .filter(|cached| {
            nested_loop_clauses_bound(&current_loop_clauses)
                && scoped_template.label().is_none()
                && cached.function_block == std::ptr::from_ref(function_block) as usize
                && cached.parsed_function == std::ptr::from_ref(parsed_function) as usize
                && Arc::ptr_eq(
                    &cached.start_facts,
                    &proof_context.constants.execution_start_facts,
                )
                && cached.function_entry_state == proof_context.constants.function_entry_state
                && cached.initial_state == initial_state
                && (named_arguments.is_some_and(|args| Arc::ptr_eq(&cached.arguments, args))
                    || cached.arguments.as_ref() == arguments)
                && execution
                    .presentation
                    .frontier_loop_clauses
                    .suffix_since(&cached.frontier_clauses)
                    .is_some_and(|added| added == [cached.bound_clause.clone()])
        });
    let spliced = match extendable {
        Some(cached) => annotated_loop_function_extending(
            &cached.annotation,
            &bound_function_block,
            parsed_function,
            &initial_state,
            arguments,
            proof_context.spec_definitions.without_termination(),
            frame_entry,
            loop_index,
            &source_layout,
        )?,
        None => None,
    };
    let annotation = match spliced {
        Some(annotation) => annotation,
        None => annotated_loop_function(
            &bound_function_block,
            parsed_function,
            &initial_state,
            arguments,
            proof_context.spec_definitions.without_termination(),
            resource_environment,
            frame_entry,
            loop_index,
            &source_layout,
        )?,
    };
    #[cfg(debug_assertions)]
    if crate::surface::lowering::loop_annotation_check_enabled() {
        crate::instrumentation::uncharged_debug_check(|| {
            let whole = annotated_function_with_assumptions(
                &bound_function_block,
                parsed_function,
                &initial_state,
                arguments,
                proof_context.spec_definitions.without_termination(),
                resource_environment,
                frame_entry,
            )
            .unwrap_or_else(|error| {
                panic!(
                    "the whole-function walk refuses loop({loop_index}): {}",
                    error.message()
                )
            });
            assert!(
                &whole == annotation.function(),
                "loop({loop_index})'s annotation differs from the whole-function walk's"
            );
        });
    }
    let annotated = annotation.function().clone();
    let known_current_loop = annotation.current_loop().cloned();
    execution.presentation.loop_annotation = Some(Arc::new(LoopAnnotationCache {
        function_block: std::ptr::from_ref(function_block) as usize,
        parsed_function: std::ptr::from_ref(parsed_function) as usize,
        start_facts: proof_context.constants.execution_start_facts.clone(),
        function_entry_state: proof_context.constants.function_entry_state.clone(),
        initial_state: initial_state.clone(),
        arguments: named_arguments.cloned().unwrap_or_else(|| arguments.into()),
        frontier_clauses: execution.presentation.frontier_loop_clauses.clone(),
        bound_function_block: bound_function_block.clone(),
        bound_nested_clauses: current_loop_clauses.len() > 1,
        bound_clause: scoped_template.bound_to_loop(loop_index),
        annotation,
    }));
    if execution.core.frontier.is_at_function_entry() {
        // A proof split or member exchange can already have bound the
        // arguments. Rebinding from the caller would lose any resources
        // folded since then, even though no C statement has run.
        if !execution.core.frontier.entry_member_prefix {
            *state = program_function_entry_state(&initial_state, &annotated, arguments)
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "`{claim_label}` tactic {tactic_index}: `loop` could not bind function arguments"
                    ))
                })?;
            execution.core.frontier.execution_start_state = Some(initial_state.clone());
        }
        execution.core.frontier.position = FrontierPosition::StatementEntry {
            remaining: annotated.body().clone().into(),
        };
    }
    let mut found_loop_index = 0;
    #[cfg(debug_assertions)]
    if crate::surface::lowering::loop_annotation_check_enabled()
        && let Some(known) = &known_current_loop
    {
        crate::instrumentation::uncharged_debug_check(|| {
            assert!(
                kernel_loop_by_index(annotated.body(), loop_index, &mut 0) == Some(known),
                "loop({loop_index})'s lowered loop differs from the one its body holds"
            );
        });
    }
    let current_loop = known_current_loop
        .or_else(|| {
            kernel_loop_by_index(annotated.body(), loop_index, &mut found_loop_index).cloned()
        })
        .ok_or_else(|| {
            ClickError::new(format!(
                "`{claim_label}` tactic {tactic_index}: `loop` could not lower loop({loop_index}) at region({statement_index})"
            ))
        })?;

    let loop_certificates = std::cell::RefCell::new(LoopProofCertificates::default());
    let loop_source = FrontierLoopProofSource::new(
        loop_template,
        proof_context.constants.proof_site.clone(),
        claim_label,
        tactic_index,
        source_index,
    );
    // `old(...)` in this loop's clauses is the function entry, not the point
    // the C execution happened to start from. A proof that unfolds a binder
    // before its first `step()` starts the frontier in a state that does not
    // hold the instance at all, and one that refolds it there starts in a
    // state holding a later generation; reading `old(name.field)` out of
    // either makes the same invariant mean two different things. The checked
    // contract entry state is the one reference, exactly as
    // `ExecutionProofContext::old_reference_state` resolves it elsewhere.
    let old_reference_state = proof_context
        .constants
        .function_entry_state
        .clone()
        .unwrap_or_else(|| initial_state.clone());
    let proof_environment = ExecutionProofEnvironment {
        initial_state: &old_reference_state,
        function_block: &bound_function_block,
        parsed_function,
        function_environment,
        spec_definitions: proof_context.spec_definitions.without_termination(),
        resource_environment,
        theorem_environment,
        function: &annotated,
        loop_source: proof_context.function,
        loop_owner: proof_context
            .constants
            .entry_context
            .as_ref()
            .and_then(|entry| entry.strategy_root.as_ref().or(entry.completion.as_ref())),
        arguments,
        parent_constants: &proof_context.constants,
        surface_propositions: &execution.presentation.surface_propositions,
        source_layout: &source_layout,
        function_source_registry: proof_context.function_source_registry(),
        frontier_loop_certificates: &loop_certificates,
        frontier_loop_source: &loop_source,
        proof_locals: proof_locals.clone(),
    };
    let case_path = execution
        .presentation
        .case_assumptions
        .iter()
        .map(ProofCaseChoice::from)
        .collect();
    let mut verified_loop_rules = Vec::new();
    let mut next_statement_index = statement_index;
    let mut next_loop_index = loop_index;
    let exit_contexts = verify_execution_proofs_forward(
        expansion_capture,
        &current_loop,
        vec![PlanningExecutionContext {
            state: state.clone(),
            pure_facts: available_pure_facts.clone(),
            surface_propositions: execution.presentation.surface_propositions.clone(),
            recorded_states: execution.presentation.recorded_states.clone(),
            case_path,
            next_opaque_call: execution.core.next_opaque_call,
            next_kernel_variable: execution.core.kernel_variable_mark(),
            finishes_loop_guard: false,
            resume_at_statement: None,
        }],
        &mut next_statement_index,
        &mut next_loop_index,
        &proof_environment,
        &mut verified_loop_rules,
    )?;
    if let Some((resolved, written)) =
        resolved_exit_interface.zip(loop_template.ensuring.as_deref())
        && !resolved.is_empty()
    {
        // A test after the body, or one that changes state, fails at a state
        // the invariants do not describe.
        let loses_last_pass = loop_template.otherwise_proof().is_none()
            && matches!(&current_loop, ProgramStatement::Loop { test, .. }
                if test.entry_condition().is_none());
        // Normal exits have already joined. Early returns never enter this
        // continuation, and forward jumps leave through their own labels.
        for exit in exit_contexts
            .iter()
            .filter(|exit| !exit.finishes_loop_guard && exit.resume_at_statement.is_none())
        {
            let mut successor = execution.clone();
            successor.core.state = exit.state.clone().into();
            successor.presentation.recorded_states = exit.recorded_states.clone();
            check_concrete_branch_interface(
                "loop ensuring",
                resolved,
                written,
                &mut successor,
                proof_context,
                &Default::default(),
                &Default::default(),
                exit.pure_facts.store(),
                None,
            )
            .map_err(|error| {
                let error = error.with_failed_tactic("loop");
                if loses_last_pass {
                    error.with_unproved_requirement_help(
                        "what this loop's last pass or failed test establishes reaches the exit only through the loop's `otherwise` block; state the fact there with `otherwise { have ...; }`",
                    )
                } else {
                    error
                }
            })?;
        }
    }
    let loop_rule = verified_loop_rules
        .pop()
        .ok_or_else(|| {
            ClickError::new(format!(
                "`{claim_label}` tactic {tactic_index}: `loop` did not construct a verified rule for loop({loop_index})"
            ))
        })?
        .with_composite_resource_definitions(
            annotated.composite_resource_definitions().iter().cloned(),
        );
    for rule in verified_loop_rules {
        execution.core.frontier_loop_rules.push(rule);
    }
    let loop_exit_condition = match &current_loop {
        ProgramStatement::Loop {
            test: loop_test, ..
        } => loop_test
            .entry_condition()
            .map(|condition| {
                surface_program_condition(
                    condition,
                    &execution.core.state,
                    Some(&execution.presentation.recorded_states),
                )
                .map(|condition| SyntaxProposition::Not(Box::new(condition)))
            })
            .transpose()?,
        _ => None,
    };
    let certificates = loop_certificates.borrow().clone();
    execution.presentation.loop_return_proofs.insert(
        loop_index,
        PlannedLoopReturns {
            paths: Arc::new(certificates.returns.clone()),
            entry_facts: entry_facts.clone(),
        },
    );
    let mut expanded_loop = loop_template.bound_to_loop(loop_index);
    expanded_loop.source_occurrence = Some(source_index);
    expanded_loop.initialize_proof = Some(SourceProof::Script(
        certificates
            .initialize
            .as_ref()
            .map(|certificate| certificate.to_proof_tactics().to_vec())
            .unwrap_or_else(|| vec![ProofTactic::CloseByFact]),
    ));
    expanded_loop.preserve_proof = Some(SourceProof::Script(
        certificates
            .preserve
            .as_ref()
            .map(|certificate| certificate.to_proof_tactics().to_vec())
            .unwrap_or_else(|| vec![ProofTactic::CloseByFact]),
    ));
    if loop_template.otherwise_proof().is_some() {
        expanded_loop.otherwise_proof = Some(SourceProof::Script(
            certificates
                .otherwise
                .as_ref()
                .map_or_else(Vec::new, |(certificate, _)| {
                    certificate.to_proof_tactics().to_vec()
                }),
        ));
    }
    // The claim's environment with every frontier rule before this one,
    // extended from the one the previous loop on this path built.
    let earlier_rules = Arc::new(LoopRuleEnvironment::extending(
        execution.presentation.loop_rule_environment.as_deref(),
        function_environment,
        &execution.core.frontier_loop_rules,
    ));
    let local_function_environment = earlier_rules
        .environment
        .clone()
        .with_verified_loop_rules(std::iter::once(loop_rule.clone()));
    execution.presentation.loop_rule_environment = Some(earlier_rules);

    if let FrontierPosition::StatementEntry { remaining } = &execution.core.frontier.position {
        // The current loop, annotated, in place of the source operation the
        // frontier is at; the statements after it keep their tree, so this
        // rebuilds only the path to that operation rather than every
        // statement after the loop.
        execution.core.frontier.position = FrontierPosition::StatementEntry {
            remaining: with_next_source_operation_replaced(remaining, current_loop).into(),
        };
    }

    let loop_context = proof_context.with_loop_binding(
        &bound_function_block,
        &annotated,
        &local_function_environment,
    );
    let (introduced, mut guard) =
        execute_verified_loop_step(execution, &loop_context, available_pure_facts)?;
    execution.record_terminal_loop_return_proofs(&certificates.returns)?;
    // A loop that leaves on one path names that pass's points after it: its
    // calls, its test and its body's statements, as the pass recorded them.
    // Several leaving paths would give one name several states, so then none
    // is recorded.
    match certificates.exit_points.get(&loop_index).map(Vec::as_slice) {
        Some([points]) => execution
            .presentation
            .recorded_states
            .record_region_points(points),
        Some(paths) if paths.len() > 1 => execution
            .presentation
            .recorded_states
            .record_ambiguous_exit_points(loop_index, paths),
        _ => {}
    }
    // Applying the rule can retain identities from the head or a body
    // join even when no normal planning context survives (for example,
    // a guard-false exit from a do-while loop).
    let rule_mark = certificates.next_kernel_variable;
    if rule_mark > execution.core.kernel_variable_mark() {
        execution
            .core
            .advance_kernel_variable_mark(rule_mark)
            .map_err(|message| {
                ClickError::new(format!("`{claim_label}` tactic {tactic_index}: {message}"))
            })?;
    }
    let state: &mut ExecutionState = &mut execution.core.state;
    if let Some(exit_condition) = loop_exit_condition.filter(|_| {
        execution
            .presentation
            .recorded_states
            .get(&ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Loop(loop_index),
                kind: ProgramPointKind::Exit,
            }))
            .is_some()
    }) {
        let exit_point = ProgramPointRef {
            region: CodeRegionRef::Loop(loop_index),
            kind: ProgramPointKind::Exit,
        };
        let exit_surface = surface_at_program_point(&exit_condition, &exit_point)?;
        let lowered_exit_condition = lower_fixed_state_proposition(
            &exit_surface,
            available_pure_facts,
            proof_context.parameter_binding(),
            FixedStateFrame::new(&initial_state, state, None, &execution.presentation.recorded_states),
            proof_context.spec_definitions.without_termination(),
        )
        .map_err(|message| {
            ClickError::new(format!(
                "`{claim_label}` tactic {tactic_index}: could not lower loop({loop_index}) exit condition: {message}"
            ))
        })?;
        if available_pure_facts.contains(&lowered_exit_condition) {
            execution
                .presentation
                .surface_propositions
                .record_lowering(&exit_surface, &lowered_exit_condition)?;
        }
    }
    execution
        .presentation
        .frontier_loop_clauses
        .push(scoped_template.bound_to_loop(loop_index));
    if let Some(FinishingLoopGuard::Separate(private)) = &mut guard {
        private
            .execution
            .core
            .advance_kernel_variable_mark(execution.core.kernel_variable_mark())
            .map_err(|message| {
                ClickError::new(format!("`{claim_label}` tactic {tactic_index}: {message}"))
            })?;
        private
            .execution
            .presentation
            .frontier_loop_clauses
            .push(scoped_template.bound_to_loop(loop_index));
        private
            .execution
            .core
            .frontier_loop_rules
            .push(loop_rule.clone());
    }
    execution.core.frontier_loop_rules.push(loop_rule);
    let guard = guard
        .map(|guard| {
            let transfer = certificates
                .otherwise
                .as_ref()
                .and_then(|(_, transfer)| *transfer)
                .ok_or_else(|| ClickError::new("a finishing loop guard lost its source cursor"))?;
            Ok::<_, ClickError>((guard, transfer))
        })
        .transpose()?;
    Ok((expanded_loop, introduced, guard))
}

/// A loop label names one loop on an execution path. `at(label.exit, ...)`
/// and `label` regions resolve through the clause that declared it, so a
/// second `loop label` at another loop would make the same name mean two
/// program points.
fn refuse_rebound_loop_labels(
    function_block: &FunctionBlock,
    claim_label: &str,
    tactic_index: usize,
) -> Result<(), ClickError> {
    // The clause list keeps the labels naming two regions: with none, the
    // walk below finds nothing.
    if !function_block.structural_clauses().has_rebound_label() {
        return Ok(());
    }
    let mut bound = BTreeMap::<&str, &CodeRegion>::new();
    for clause in function_block.structural_clauses() {
        let Some(label) = clause.label() else {
            continue;
        };
        if let Some(previous) = bound.insert(label, clause.region())
            && previous != clause.region()
        {
            return Err(ClickError::new(format!(
                "`{claim_label}` tactic {tactic_index}: loop label `{label}` already names {} on this execution path; give each loop its own label",
                match previous {
                    CodeRegion::Function => "function".to_string(),
                    CodeRegion::Loop(index) => format!("loop({index})"),
                    CodeRegion::Statement(index) => format!("region({index})"),
                }
            )).with_proof_refusal(ProofRefusal::Tactic).with_failed_tactic("loop"));
        }
    }
    Ok(())
}
