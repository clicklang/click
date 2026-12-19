//! Fixed-state theorem application, witness/instantiate, rewrite, and
//! transport steps.

use super::*;
use crate::kernel::proof::fact_reasoning::InstanceArgument;
use crate::kernel::proof::{CheckedProofCasePartition, OutcomeEvidenceFork, OutcomeForkArm};
use crate::surface::proof::driver::branching::{
    ArmResult, PartitionStep, SequenceStack, interpret_arms, interpret_partition_sequence,
};
use crate::surface::proof::smart_closures::SelectedTheoremPremises;

const MAX_EXISTENTIAL_PROJECTION_WORK: usize = 4096;

/// The typed lexical bindings of a deferred proof node on one outcome.
pub(in crate::surface::proof) struct OutcomeBindings<'a> {
    pub(in crate::surface::proof) values: Option<&'a PersistentBinderMap<SyntaxTerm>>,
    pub(in crate::surface::proof) integers:
        Option<&'a PersistentBinderMap<crate::kernel::SpecIntegerExpression>>,
}

impl OutcomeEvidence {
    fn bindings_at<'a>(
        &'a self,
        scope: Option<usize>,
        lexical_values: Option<&'a PersistentBinderMap<SyntaxTerm>>,
    ) -> OutcomeBindings<'a> {
        let arm = scope.and_then(|scope| self.match_arms.get(&scope));
        let bound = self
            .branch_decisions
            .partition_binding
            .as_ref()
            .filter(|binding| binding.scope == scope)
            .map(|binding| binding.checked.state.locals());
        OutcomeBindings {
            values: lexical_values
                .or_else(|| bound.map(|l| &l.values))
                .or_else(|| arm.map(|arm| &arm.values)),
            integers: bound
                .map(|l| &l.integer_values)
                .or_else(|| arm.map(|arm| &arm.integers)),
        }
    }
}

type OutcomeCursor<'a> = SequenceStack<'a, DeferredPostExecutionTactic, Option<usize>, ()>;

fn outcome_cursor(
    steps: &[DeferredPostExecutionTactic],
    scope: Option<usize>,
) -> OutcomeCursor<'_> {
    let mut cursor = SequenceStack::new(std::iter::empty(), None, |_| false, None);
    cursor.enter(steps, scope, Some(()), None);
    cursor
}

/// The lexical cursor belongs to the interpreter. Only a selected execution
/// route or a private suffix can inherit an unjoined outer continuation.
fn arm_cursor<'a>(
    parent: Option<&OutcomeCursor<'a>>,
    steps: &'a [DeferredPostExecutionTactic],
    scope: Option<usize>,
) -> OutcomeCursor<'a> {
    if let Some(mut cursor) = parent.cloned() {
        cursor.enter(steps, scope, Some(()), None);
        cursor
    } else {
        outcome_cursor(steps, scope)
    }
}

struct OutcomeCase<'a> {
    scope: Option<usize>,
    lexical_bindings: Option<&'a PersistentBinderMap<SyntaxTerm>>,
    occurrence: usize,
    bound_guard: bool,
    fingerprint: u64,
    condition: &'a SyntaxProposition,
    /// `condition` is a `cases` disjunction whose two sides the arms take,
    /// rather than an `if` condition and its negation.
    disjunction: bool,
    execution_route: Option<usize>,
    arms: [&'a [DeferredPostExecutionTactic]; 2],
    parent: Option<OutcomeCursor<'a>>,
}

/// A constructor `match` at a returned outcome: each live constructor case
/// takes the arm written for it.
struct OutcomeMatch<'a> {
    scope: Option<usize>,
    lexical_bindings: Option<&'a PersistentBinderMap<SyntaxTerm>>,
    occurrence: usize,
    source: &'a ProofMatch,
    arms: &'a [DeferredArm],
    parent: Option<OutcomeCursor<'a>>,
}

struct OutcomeLeaf {
    evidence: OutcomeEvidence,
    facts: Vec<Proposition>,
    authority: PureFactStore,
    query: PureFactStore,
    visit: OutcomeVisit,
}

/// Where one path's constructor cases for a deferred `match` come from:
/// given the match, the path's query facts and the authority facts, the
/// checked partition of the scrutinee's value on the path and each written
/// arm's case and bindings.
type OutcomeMatchPartition<'f> = dyn Fn(
        &ProofMatch,
        &PureFactStore,
        &PureFactStore,
        OutcomeBindings<'_>,
    ) -> Result<super::match_cases::OutcomeMatchCases, ClickError>
    + 'f;

#[derive(Clone, Copy, PartialEq)]
enum OutcomeVisit {
    JoinRoot,
    Continuing,
    Departed,
}

struct OutcomePartitioner<'a> {
    /// Capture the root only when reached through a linear prefix.
    join_root: Option<usize>,
    joining: bool,
    base: usize,
    leaves: Vec<OutcomeLeaf>,
    coverage: crate::surface::proof::claim_proofs::ReturnCoverage,
    prepare: &'a dyn Fn(
        &DeferredPostExecutionTactic,
        &[Proposition],
        &OutcomeEvidence,
        OutcomeBindings<'_>,
        Option<&PreparedReturnStep>,
    ) -> Result<PreparedReturnStep, ClickError>,
    lower: &'a dyn Fn(
        &SyntaxProposition,
        &[Proposition],
        OutcomeBindings<'_>,
    ) -> Result<Proposition, ClickError>,
    match_cases: &'a OutcomeMatchPartition<'a>,
    prove: &'a dyn Fn(
        &SyntaxProposition,
        Option<&DeferredPostExecutionTactic>,
        &PureFactStore,
        &OutcomeEvidence,
        OutcomeBindings<'_>,
    ) -> Result<
        (Proposition, ProofCertificate, Option<PreparedReturnHave>),
        ClickError,
    >,
    emit: &'a mut dyn FnMut(&[Proposition], OutcomeEvidence, OutcomeVisit),
}

impl OutcomePartitioner<'_> {
    /// Retain private traces in kernel order. A single survivor can pass
    /// on its assumptions. With multiple survivors the ordered checker
    /// publishes common facts, so partitioning resumes at the parent.
    fn rejoin_for_continuation(
        &mut self,
        site: usize,
        start: usize,
        parent: &OutcomeEvidence,
        fork: OutcomeEvidenceFork,
    ) -> Result<(Option<OutcomeLeaf>, OutcomeEvidenceFork), ClickError> {
        let mut leaves = self.leaves.split_off(start);
        if leaves.len() == 1 {
            return Ok((leaves.pop(), fork));
        }
        let mut routes = Vec::with_capacity(leaves.len());
        let mut continuing = Vec::new();
        let mut survivor = None;
        for (index, leaf) in leaves.into_iter().enumerate() {
            let continues = leaf.visit == OutcomeVisit::Continuing;
            let edges = leaf
                .evidence
                .branch_decisions
                .return_sites
                .suffix_since(&parent.branch_decisions.return_sites)
                .ok_or_else(|| ClickError::new("return split lost its parent route"))?;
            routes.push((continues, edges));
            if continues {
                continuing.push(index);
                survivor = Some(leaf);
            } else {
                self.leaves.push(leaf);
            }
        }
        if continuing.len() != 1 {
            survivor = None;
        } else if let Some(leaf) = &mut survivor {
            leaf.evidence.branch_decisions.return_sites =
                parent.branch_decisions.return_sites.clone();
        }
        self.coverage.nested.insert(site, routes);
        Ok((
            survivor,
            OutcomeEvidenceFork::Rejoin {
                fork: Box::new(fork),
                continuing,
            },
        ))
    }
}

/// Partitions one path at a deferred `match`: the path's scrutinee value
/// splits into the live constructor cases, and each case continues in the
/// arm written for it, with that arm and its bindings recorded on the path.
fn partition_outcome_match(
    partitioner: &mut OutcomePartitioner<'_>,
    node: &OutcomeMatch<'_>,
    authority: &PureFactStore,
    query: &PureFactStore,
    facts: &mut Vec<Proposition>,
    outcome_evidence: OutcomeEvidence,
) -> Result<ArmResult<(), OutcomeEvidenceFork>, ClickError> {
    let bindings = outcome_evidence.bindings_at(node.scope, node.lexical_bindings);
    let cases = (partitioner.match_cases)(node.source, query, authority, bindings)?;
    let checked = interpret_arms(
        cases.partition.live_cases(),
        |case| {
            let selection = cases.arm(case)?;
            let written = selection.written;
            let arm_facts = cases
                .partition
                .facts_for_case(case)
                .ok_or_else(|| ClickError::new("a `match` constructor case has no facts"))?;
            let added = cases
                .partition
                .case_fact(case)
                .into_iter()
                .chain(cases.partition.additions_for_case(case))
                .cloned()
                .collect::<Vec<_>>();
            let mut child = outcome_evidence.clone();
            child
                .branch_decisions
                .return_sites
                .push((node.occurrence, written));
            child.match_arms = child.match_arms.with_inserted(node.occurrence, selection);
            let arm_query = added.iter().fold(query.clone(), |query, fact| {
                query.with_kernel_checked_fact(fact.clone())
            });
            let old_len = facts.len();
            facts.extend(added);
            let then = partition_outcome_block(
                partitioner,
                arm_cursor(
                    node.parent.as_ref(),
                    &node.arms[written],
                    Some(node.occurrence),
                ),
                &arm_facts,
                &arm_query,
                facts,
                child,
            );
            facts.truncate(old_len);
            Ok(then?.map(|then| OutcomeForkArm {
                case,
                facts: arm_facts,
                then,
            }))
        },
        |(), ()| Ok(()),
    )?;
    let partition = cases.partition.clone();
    partitioner.coverage.matches.insert(node.occurrence, cases);
    Ok(checked.map(|arms| OutcomeEvidenceFork::Split { partition, arms }))
}

/// The case one arm of a post-execution split stands for, as it records it
/// on the path: an `if` arm records its condition's polarity, a `cases` arm
/// that its own disjunct holds.
struct OutcomeArmCase<'a> {
    surface: &'a SyntaxProposition,
    lowered: &'a Proposition,
    value: bool,
}

#[allow(clippy::too_many_arguments)]
fn descend_outcome_case(
    partitioner: &mut OutcomePartitioner<'_>,
    node: &OutcomeCase<'_>,
    arm_case: OutcomeArmCase<'_>,
    take_then: bool,
    authority: &PureFactStore,
    query: &PureFactStore,
    facts: &mut Vec<Proposition>,
    outcome_evidence: OutcomeEvidence,
    fact: Option<Proposition>,
) -> Result<ArmResult<(), OutcomeEvidenceFork>, ClickError> {
    let mut child = outcome_evidence;
    child
        .branch_decisions
        .return_sites
        .push((node.occurrence, usize::from(!take_then)));
    if node.bound_guard {
        child
            .branch_decisions
            .bound_guards
            .insert(node.occurrence, take_then);
    } else {
        child.branch_decisions.push(ExecutionBranchDecision {
            disjunction_arm: None,
            fingerprint: std::sync::OnceLock::from(ExecutionBranchDecisions::key(arm_case.surface)),
            condition: arm_case.surface.clone(),
            value: arm_case.value,
        });
    }
    child
        .surface_propositions
        .record_lowering(arm_case.surface, arm_case.lowered)?;
    let old_len = facts.len();
    if let Some(fact) = fact {
        facts.push(fact);
    }
    let result = partition_outcome_block(
        partitioner,
        arm_cursor(
            node.parent.as_ref(),
            node.arms[usize::from(!take_then)],
            node.scope,
        ),
        authority,
        query,
        facts,
        child,
    );
    facts.truncate(old_len);
    result
}

fn partition_outcome_cases(
    partitioner: &mut OutcomePartitioner<'_>,
    cursor: OutcomeCursor<'_>,
    authority: &PureFactStore,
    query: &PureFactStore,
    facts: &mut Vec<Proposition>,
    evidence: OutcomeEvidence,
) -> Result<ArmResult<(), OutcomeEvidenceFork>, ClickError> {
    let fork = partition_outcome_block(partitioner, cursor, authority, query, facts, evidence)?;
    for mut leaf in partitioner.leaves.drain(..) {
        leaf.evidence.branch_decisions.partition_binding = None;
        facts.truncate(partitioner.base);
        facts.extend(leaf.facts);
        (partitioner.emit)(facts, leaf.evidence, leaf.visit);
    }
    facts.truncate(partitioner.base);
    Ok(fork)
}

struct OutcomeBlock<'a, 'p> {
    partitioner: &'a mut OutcomePartitioner<'p>,
    facts: &'a mut Vec<Proposition>,
    authority: PureFactStore,
    query: PureFactStore,
    evidence: OutcomeEvidence,
    sequence: Vec<OutcomeEvidenceFork>,
}

struct OutcomeSplit {
    site: usize,
    start: usize,
    fork: OutcomeEvidenceFork,
}

impl OutcomeBlock<'_, '_> {
    fn classify(
        &self,
        step: &DeferredPostExecutionTactic,
        scope: &Option<usize>,
        has_prefix: bool,
    ) -> Result<PartitionStep, ClickError> {
        check_verification_deadline()?;
        let partitioner = &self.partitioner;
        Ok(match &step.tactic {
            PostExecutionTactic::Leaf(ProofTactic::Finish) => PartitionStep::Finish,
            PostExecutionTactic::Leaf(tactic)
                if deferred_value_binders(tactic).next().is_some() =>
            {
                PartitionStep::Bind
            }
            PostExecutionTactic::Open { body: Some(_), .. }
            | PostExecutionTactic::CloseOpen {
                restoration: None, ..
            } => PartitionStep::Bind,
            // Keep resource exchanges in order when a later operation
            // needs the current resource context to lower a split.
            PostExecutionTactic::Leaf(
                ProofTactic::UnfoldResource(_)
                | ProofTactic::FoldResource(_)
                | ProofTactic::CreateResource(_)
                | ProofTactic::DestroyResource(_)
                | ProofTactic::ReleaseView(_)
                | ProofTactic::UserTactic(_)
                | ProofTactic::Iterated(_),
            )
            | PostExecutionTactic::ResourceStepProved(_)
            | PostExecutionTactic::Have(_) => PartitionStep::Defer,
            PostExecutionTactic::If { .. } | PostExecutionTactic::Match { .. } => {
                // While routing a shared block, leave written haves to the
                // ordered checker. They may use facts exported by an earlier
                // join that are not available in this partition context.
                // Only a disjunction missing its coverage needs the prefix.
                let needs_prefix = if !partitioner.joining
                    || (step.reads_deferred_binding
                        && matches!(
                            step.tactic,
                            PostExecutionTactic::If {
                                disjunction: true,
                                ..
                            }
                        )) {
                    true
                } else if has_prefix
                    && let PostExecutionTactic::If {
                        disjunction: true,
                        condition,
                        ..
                    } = &step.tactic
                {
                    let bindings = self
                        .evidence
                        .bindings_at(*scope, step.lexical_bindings.as_ref());
                    let goal = (partitioner.lower)(condition, self.facts, bindings)?;
                    !self.authority.contains_top_level(&goal)
                } else {
                    false
                };
                PartitionStep::Fork {
                    shared: partitioner.joining
                        && step.source_index < SYNTHETIC_CASES_SOURCE_INDEX_BASE,
                    needs_prefix,
                }
            }
            _ => PartitionStep::Skip,
        })
    }

    fn join(&mut self, split: OutcomeSplit) -> Result<(), ClickError> {
        let (survivor, fork) = self.partitioner.rejoin_for_continuation(
            split.site,
            split.start,
            &self.evidence,
            split.fork,
        )?;
        if let Some(leaf) = survivor {
            self.authority = leaf.authority;
            self.query = leaf.query;
            let enclosing = self.evidence.branch_decisions.partition_binding.take();
            self.evidence = leaf.evidence;
            self.evidence.branch_decisions.partition_binding = enclosing;
            self.facts.truncate(self.partitioner.base);
            self.facts.extend(leaf.facts);
        }
        if matches!(fork, OutcomeEvidenceFork::Rejoin { .. }) {
            self.evidence
                .branch_decisions
                .rejoined_sites
                .insert(split.site, ());
        }
        if !matches!(fork, OutcomeEvidenceFork::Keep) {
            self.sequence.push(fork);
        }
        Ok(())
    }

    fn prove_prefix<'s>(
        &mut self,
        prefix: impl Iterator<Item = (Option<usize>, &'s DeferredPostExecutionTactic)>,
    ) -> Result<(), ClickError> {
        let Self {
            partitioner,
            facts,
            authority,
            query,
            evidence,
            ..
        } = self;
        for (scope, source) in prefix {
            let occurrence = source.source_index;
            if !matches!(source.tactic, PostExecutionTactic::Have(_)) {
                let bindings = evidence.bindings_at(scope, source.lexical_bindings.as_ref());
                let closing = matches!(source.tactic, PostExecutionTactic::CloseOpen { .. });
                let opening = partitioner.coverage.steps.get(&occurrence).map(Arc::as_ref);
                let checked = Arc::new((partitioner.prepare)(
                    source, facts, evidence, bindings, opening,
                )?);
                for fact in &checked.delta {
                    facts.push(fact.clone());
                    *authority = authority.with_kernel_checked_fact(fact.clone());
                    *query = query.with_kernel_checked_fact(fact.clone());
                }
                evidence.branch_decisions.partition_binding = Some(PartitionBinding {
                    scope,
                    next_fact: facts.len(),
                    checked: checked.clone(),
                });
                let steps = if closing {
                    &mut partitioner.coverage.restorations
                } else {
                    &mut partitioner.coverage.steps
                };
                steps.insert(occurrence, checked);
                continue;
            }
            if evidence.checked_haves.contains_key(&occurrence) {
                continue;
            }
            let have = source.tactic.have().expect("deferred fact");
            let bindings = evidence.bindings_at(scope, source.lexical_bindings.as_ref());
            let (kernel, checked, prepared) =
                (partitioner.prove)(&have.proposition, Some(source), query, evidence, bindings)?;
            evidence
                .surface_propositions
                .record_lowering(&have.proposition, &kernel)?;
            evidence.checked_haves.insert(occurrence, Arc::new(checked));
            if let Some(prepared) = prepared {
                partitioner.coverage.haves.insert(occurrence, prepared);
            }
            let fact = kernel;
            facts.push(fact.clone());
            *authority = authority.with_kernel_checked_fact(fact.clone());
            *query = query.with_kernel_checked_fact(fact);
        }
        Ok(())
    }

    fn fork<'s>(
        &mut self,
        step: &'s DeferredPostExecutionTactic,
        scope: Option<usize>,
        prefix: impl Iterator<Item = (Option<usize>, &'s DeferredPostExecutionTactic)>,
        parent: Option<OutcomeCursor<'s>>,
    ) -> Result<ArmResult<(), OutcomeSplit>, ClickError> {
        self.prove_prefix(prefix)?;
        let Self {
            partitioner,
            facts,
            authority,
            query,
            evidence,
            ..
        } = self;
        let occurrence = step.source_index;
        let root = partitioner.join_root == Some(occurrence);
        if root {
            partitioner.join_root = None;
            partitioner.joining = true;
            (partitioner.emit)(facts, evidence.clone(), OutcomeVisit::JoinRoot);
        }
        let start = partitioner.leaves.len();
        let lexical_bindings = step.lexical_bindings.as_ref();
        let checked = match &step.tactic {
            PostExecutionTactic::If {
                condition,
                disjunction,
                execution_route,
                then_tactics,
                else_tactics,
                ..
            } => partition_outcome_if(
                partitioner,
                &OutcomeCase {
                    scope,
                    lexical_bindings,
                    occurrence,
                    bound_guard: step.reads_deferred_binding,
                    fingerprint: ExecutionBranchDecisions::key(condition),
                    condition,
                    disjunction: *disjunction,
                    execution_route: *execution_route,
                    arms: [then_tactics, else_tactics],
                    parent,
                },
                authority,
                query,
                facts,
                evidence.clone(),
            )?,
            PostExecutionTactic::Match { source, arms, .. } => partition_outcome_match(
                partitioner,
                &OutcomeMatch {
                    scope,
                    lexical_bindings,
                    occurrence,
                    source,
                    arms,
                    parent,
                },
                authority,
                query,
                facts,
                evidence.clone(),
            )?,
            _ => unreachable!(),
        };
        Ok(checked.map(|fork| OutcomeSplit {
            site: occurrence,
            start,
            fork,
        }))
    }
}

fn partition_outcome_block(
    partitioner: &mut OutcomePartitioner<'_>,
    cursor: OutcomeCursor<'_>,
    authority: &PureFactStore,
    query: &PureFactStore,
    facts: &mut Vec<Proposition>,
    evidence: OutcomeEvidence,
) -> Result<ArmResult<(), OutcomeEvidenceFork>, ClickError> {
    let mut block = OutcomeBlock {
        partitioner,
        facts,
        authority: authority.clone(),
        query: query.clone(),
        evidence,
        sequence: Vec::new(),
    };
    let checked = interpret_partition_sequence(
        cursor,
        &mut block,
        DeferredPostExecutionTactic::scope_body,
        OutcomeBlock::classify,
        OutcomeBlock::join,
        |block, step, scope, prefix, parent| block.fork(step, scope, prefix, parent),
    )?;
    Ok(complete_partition(block, checked))
}

// Build the leaf and its retained stores after descent. The temporary
// copies used to publish a leaf must not occupy every recursive frame.
fn complete_partition(
    block: OutcomeBlock<'_, '_>,
    checked: ArmResult<(), Option<OutcomeSplit>>,
) -> ArmResult<(), OutcomeEvidenceFork> {
    let OutcomeBlock {
        partitioner,
        facts,
        authority,
        query,
        evidence,
        mut sequence,
    } = block;
    let checked = if checked.evidence.is_none() && query.holds_false() {
        ArmResult::continuing((), None).refute()
    } else {
        checked
    };
    let terminal = checked.continuation.is_none();
    let mut result = checked.map(|split| {
        if let Some(split) = split {
            if terminal {
                for leaf in &mut partitioner.leaves[split.start..] {
                    leaf.visit = OutcomeVisit::Departed;
                }
            }
            return split.fork;
        }
        partitioner.leaves.push(OutcomeLeaf {
            evidence,
            facts: facts[partitioner.base..].to_vec(),
            authority,
            query,
            visit: if terminal {
                OutcomeVisit::Departed
            } else {
                OutcomeVisit::Continuing
            },
        });
        OutcomeEvidenceFork::Keep
    });
    if !sequence.is_empty() {
        sequence.push(result.evidence);
        result.evidence = OutcomeEvidenceFork::Sequence(sequence);
    }
    result
}

fn partition_outcome_if(
    partitioner: &mut OutcomePartitioner<'_>,
    node: &OutcomeCase<'_>,
    authority: &PureFactStore,
    query: &PureFactStore,
    facts: &mut Vec<Proposition>,
    mut outcome_evidence: OutcomeEvidence,
) -> Result<ArmResult<(), OutcomeEvidenceFork>, ClickError> {
    // Retained C and proof case decisions already choose this source arm.
    // Consult them at every nested node, not only at the root: re-lowering
    // a short-circuit condition can otherwise lose its checked truth value
    // and fork an inconsistent descendant. A `cases` arm recorded that its
    // own disjunct holds.
    let arm_surfaces = if node.disjunction {
        let Some((left, right)) = crate::surface::split_case_disjunction(node.condition) else {
            return Err(ClickError::new(
                "a post-execution `cases` split is not on a disjunction",
            ));
        };
        Some([left, right])
    } else {
        None
    };
    let recorded = match (node.execution_route, &arm_surfaces) {
        (Some(position), _) => Some(
            outcome_evidence
                .branch_decisions
                .value_for_route(position)?,
        ),
        (None, _) if node.bound_guard => outcome_evidence
            .branch_decisions
            .bound_guards
            .get(&node.occurrence)
            .copied(),
        (None, None) => outcome_evidence
            .branch_decisions
            .value_for_key(node.condition, node.fingerprint)?,
        (None, Some([left, right])) => {
            let holds = |surface: &SyntaxProposition| {
                outcome_evidence
                    .branch_decisions
                    .value_for_key(surface, ExecutionBranchDecisions::key(surface))
                    .map(|value| value == Some(true))
            };
            if holds(left)? {
                Some(true)
            } else if holds(right)? {
                Some(false)
            } else {
                None
            }
        }
    };
    if let Some(value) = recorded {
        outcome_evidence
            .branch_decisions
            .return_sites
            .push((node.occurrence, usize::from(!value)));
        return partition_outcome_block(
            partitioner,
            arm_cursor(
                node.parent.as_ref(),
                node.arms[usize::from(!value)],
                node.scope,
            ),
            authority,
            query,
            facts,
            outcome_evidence,
        );
    }
    let bindings = outcome_evidence.bindings_at(node.scope, node.lexical_bindings);
    let lowered = (partitioner.lower)(node.condition, facts, bindings)?;
    // The two cases: an `if` condition and its negation, or the two sides
    // of the `cases` disjunction as it lowered.
    let negated_surface;
    let (cases, case_surfaces) = match &arm_surfaces {
        None => {
            negated_surface = SyntaxProposition::Not(Box::new(node.condition.clone()));
            (
                [
                    crate::kernel::canonical_condition_fact(&lowered),
                    crate::kernel::canonical_condition_fact(&Proposition::Not(Box::new(
                        lowered.clone(),
                    ))),
                ],
                [node.condition, &negated_surface],
            )
        }
        Some([left, right]) => {
            let Proposition::Or(left_fact, right_fact) = &lowered else {
                return Err(ClickError::new(
                    "a post-execution `cases` disjunction did not lower to a disjunction",
                ));
            };
            (
                [left_fact.as_ref().clone(), right_fact.as_ref().clone()],
                [left, right],
            )
        }
    };
    let arm_case = |index: usize| match &arm_surfaces {
        None => OutcomeArmCase {
            surface: node.condition,
            lowered: &lowered,
            value: index == 0,
        },
        Some(_) => OutcomeArmCase {
            surface: case_surfaces[index],
            lowered: &cases[index],
            value: true,
        },
    };
    let mut decided = crate::kernel::proof::fact_reasoning::branch_fact_lookup(query.assumptions());
    // A case the path's facts already decide selects its arm. For `cases`
    // that is a disjunct the facts establish.
    let known = if decided(&cases[0]) {
        Some(true)
    } else if decided(&cases[1]) {
        Some(false)
    } else {
        None
    };
    if let Some(take_then) = known {
        let index = usize::from(!take_then);
        return descend_outcome_case(
            partitioner,
            node,
            arm_case(index),
            take_then,
            authority,
            query,
            facts,
            outcome_evidence,
            None,
        );
    }
    let coverage = prepare_outcome_coverage(
        partitioner,
        node,
        authority,
        query,
        facts,
        &mut outcome_evidence,
        &cases,
    )?;
    let query = coverage.proved_query.as_ref().unwrap_or(query);
    // A path can carry additional query facts unavailable to the kernel
    // partition. Preserve them when the two roots differ.
    let shared = coverage.partition.is_rooted_at(query);
    let checked = interpret_arms(
        [0, 1],
        |index| {
            let fact = cases[index].clone();
            let extended;
            let arm_query = if shared {
                &coverage.arm_facts[index]
            } else {
                extended = query.with_kernel_checked_fact(fact.clone());
                &extended
            };
            descend_outcome_case(
                partitioner,
                node,
                arm_case(index),
                index == 0,
                &coverage.arm_facts[index],
                arm_query,
                facts,
                outcome_evidence.clone(),
                Some(fact),
            )
        },
        |(), ()| Ok(()),
    )?;
    Ok(checked.map(move |arms| {
        OutcomeEvidenceFork::binary(
            coverage.partition,
            coverage.arm_facts,
            arms.try_into()
                .unwrap_or_else(|_| unreachable!("binary split")),
        )
    }))
}

struct BinaryCoverage {
    partition: Arc<CheckedProofCasePartition>,
    arm_facts: [PureFactStore; 2],
    proved_query: Option<PureFactStore>,
}

// Keep the two authoritative stores and temporary coverage proof out of
// the recursive arm walk. Recorded and decided arms need neither.
fn prepare_outcome_coverage(
    partitioner: &mut OutcomePartitioner<'_>,
    node: &OutcomeCase<'_>,
    authority: &PureFactStore,
    query: &PureFactStore,
    facts: &mut Vec<Proposition>,
    outcome_evidence: &mut OutcomeEvidence,
    cases: &[Proposition; 2],
) -> Result<Box<BinaryCoverage>, ClickError> {
    // Prove exhaustiveness before introducing either arm's assumption.
    // The driver retains the ordinary nested proof for source expansion.
    let existing_partition =
        CheckedProofCasePartition::check(authority, cases[0].clone(), cases[1].clone());
    let proved_authority;
    let mut proved_query = None;
    let authority = if node.disjunction && existing_partition.is_none() {
        let bindings = outcome_evidence.bindings_at(node.scope, node.lexical_bindings);
        let (kernel, have, _) =
            (partitioner.prove)(node.condition, None, query, outcome_evidence, bindings)?;
        outcome_evidence
            .surface_propositions
            .record_lowering(node.condition, &kernel)?;
        let receipt = Arc::new((kernel.clone(), have));
        outcome_evidence.case_obligations = outcome_evidence
            .case_obligations
            .with_inserted(node.occurrence, receipt.clone());
        partitioner
            .coverage
            .disjunctions
            .insert(node.occurrence, receipt);
        facts.push(kernel.clone());
        proved_authority = authority.with_kernel_checked_fact(kernel.clone());
        proved_query = Some(query.with_kernel_checked_fact(kernel));
        &proved_authority
    } else {
        authority
    };
    let [positive, negative] = cases.clone();
    let partition = existing_partition
        .or_else(|| CheckedProofCasePartition::check(authority, positive, negative))
        .ok_or_else(|| {
            if node.disjunction {
                ClickError::new(format!(
                    "`cases` after execution requires its exact disjunction as an available fact on each outcome path: `{}`",
                    crate::surface::diagnostics::describe_click_proposition(node.condition)
                ))
            } else {
                ClickError::new("post-execution case split did not produce complementary case facts")
            }
        })?;
    let arm_facts = [0, 1].map(|index| {
        partition
            .facts_for_case(index)
            .expect("checked binary partition")
    });
    if partitioner.joining {
        partitioner
            .coverage
            .partitions
            .insert(node.occurrence, Arc::clone(&partition));
    }
    Ok(Box::new(BinaryCoverage {
        partition,
        arm_facts,
        proved_query,
    }))
}

/// An instantiated application whose arguments and conclusions are retained.
/// Only the driver may publish it, after proving its collected prerequisites.
pub(in crate::surface::proof) struct PreparedTheoremApplication {
    conclusions: Vec<Proposition>,
    pub(in crate::surface::proof) generic_instance: Option<Box<TheoremDefinition>>,
    pub(in crate::surface::proof) obligations: Vec<UnresolvedRequirement>,
}

fn range_witness_body(
    start: SyntaxTerm,
    end: SyntaxTerm,
    value: SyntaxTerm,
    body: SyntaxProposition,
) -> SyntaxProposition {
    SyntaxProposition::And(
        Box::new(SyntaxProposition::And(
            Box::new(SyntaxProposition::Comparison {
                left: start,
                operator: ComparisonOperator::LessEqual,
                right: value.clone(),
            }),
            Box::new(SyntaxProposition::Comparison {
                left: value,
                operator: ComparisonOperator::LessThan,
                right: end,
            }),
        )),
        Box::new(body),
    )
}

impl TheoremApplication {
    pub(in crate::surface::proof) fn argument_names(&self) -> BTreeSet<String> {
        self.arguments
            .iter()
            .flat_map(contract_expression_referenced_names)
            .collect()
    }
}

impl Proof<'_> {
    pub(in crate::surface::proof) fn theorem_algebraic_values(
        &self,
        names: BTreeSet<String>,
    ) -> PersistentBinderMap<crate::kernel::SpecAlgebraicExpression> {
        names
            .into_iter()
            .filter_map(|name| {
                let value = self.known_algebraic_value(&name).or_else(|| {
                    // Only pure applications can see the induction setup.
                    if !matches!(self.context.as_ref(), ProofContext::Pure(_)) {
                        return None;
                    }
                    self.structural_induction_setup()?
                        .algebraic_values
                        .get(&name)
                })?;
                Some((name, value.clone()))
            })
            .collect()
    }
}

impl<'a> Proof<'a> {
    pub(super) fn check_theorem_with_selected_premises(
        &self,
        application: &TheoremApplication,
        premises: SelectedTheoremPremises<'_>,
    ) -> Result<(CheckedFocusedTransition, Option<Box<TheoremDefinition>>), ClickError> {
        #[cfg(test)]
        let _operation = crate::kernel::search::FastOperationScope::enter(
            "check_theorem_with_selected_premises",
        );
        let resolved_application = self.resolve_theorem_application(application)?;
        let substituted;
        let surface_premises = match premises {
            SelectedTheoremPremises::Written(written) => {
                substituted = written
                    .iter()
                    .map(|premise| self.substitute_fixed_state_locals_in_proposition(premise))
                    .collect::<Result<Vec<_>, _>>()?;
                SelectedTheoremPremises::Written(&substituted)
            }
            cited @ SelectedTheoremPremises::Cited(_) => cited,
        };
        crate::surface::proof::theorem_application::with_application_source(application, || {
            let transition = match self.context.as_ref() {
                ProofContext::Pure(context) => {
                    return self.check_pure_theorem(
                        context,
                        &resolved_application,
                        surface_premises,
                    );
                }
                ProofContext::FixedState(context) => self.check_fixed_state_theorem(
                    &self.fixed_state_operation_view(context),
                    &resolved_application,
                    surface_premises,
                ),
                // A focused branch function-outcome goal applies theorems through the
                // fixed-state checker, reading its data from the goal; the effect
                // context is the frontier-wide set required by theorem checking.
                ProofContext::Execution(_) if self.focused_outcome_data().is_some() => {
                    let view = self
                        .outcome_fixed_state_view_with_effects(OutcomeEffectContext::Frontier)
                        .expect("a focused outcome judgment resolves its fixed-state view");
                    self.check_fixed_state_theorem(&view, &resolved_application, surface_premises)
                }
                ProofContext::Execution(context) => {
                    self.check_execution_theorem(context, &resolved_application, surface_premises)
                }
            }?;
            Ok((transition, None))
        })
    }

    pub(in crate::surface::proof) fn prepare_theorem_application(
        &self,
        application: &TheoremApplication,
    ) -> Result<PreparedTheoremApplication, ClickError> {
        #[cfg(test)]
        let _operation =
            crate::kernel::search::FastOperationScope::enter("prepare_theorem_application");
        if matches!(self.context.as_ref(), ProofContext::Execution(_))
            && self.is_at_function_exit()
            && self.focused_outcome_data().is_none()
        {
            return Err(self.step_error("returned theorem applications require an outcome proof"));
        }
        let (prepared, probe) =
            crate::surface::proof::execution_planning::probe_step_obligations(|| {
                crate::surface::proof::theorem_application::with_application_preparation(|| {
                    self.check_theorem_with_selected_premises(
                        application,
                        SelectedTheoremPremises::Written(&[]),
                    )
                })
            });
        let (transition, generic_instance) = prepared?;
        Ok(PreparedTheoremApplication {
            generic_instance,
            conclusions: transition.checked_facts,
            obligations: probe.recorded,
        })
    }

    pub(in crate::surface::proof) fn theorem_obligation_available(
        &self,
        requirement: &UnresolvedRequirement,
    ) -> bool {
        self.facts().pure_known_available(&requirement.proposition)
            || matches!(
                normalize_proposition(&requirement.proposition),
                NormalizedProposition::True
            )
    }

    /// Whether a requirement a bare replay would record is already met
    /// here, by the rule [`Self::theorem_obligation_available`] applies.
    pub(in crate::surface::proof) fn theorem_requirement_available(
        &self,
        requirement: &Proposition,
    ) -> bool {
        self.facts().pure_known_available(requirement)
            || matches!(
                normalize_proposition(requirement),
                NormalizedProposition::True
            )
    }

    pub(in crate::surface::proof) fn finish_prepared_theorem_application(
        &self,
        prepared: PreparedTheoremApplication,
        application: &TheoremApplication,
    ) -> Result<Self, ClickError> {
        #[cfg(test)]
        let _operation =
            crate::kernel::search::FastOperationScope::enter("finish_prepared_theorem_application");
        let mut facts = self.facts().clone();
        let mut added = Vec::new();
        for conclusion in &prepared.conclusions {
            if !facts.contains(conclusion) {
                added.push(conclusion.clone());
            }
            facts = facts.with_kernel_checked_fact(conclusion.clone());
        }
        let transition = self.checked_fact_transition(
            self.state().locals().clone(),
            facts,
            false,
            added,
            prepared.conclusions,
        );
        let state = self.publish_checked_transition(transition)?;
        Ok(Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(ProofStep::ApplyTheorem(application.clone())),
            ),
        })
    }

    pub(super) fn check_pure_theorem(
        &self,
        context: &PureProofContext<'_>,
        application: &TheoremApplication,
        premises: SelectedTheoremPremises<'_>,
    ) -> Result<(CheckedFocusedTransition, Option<Box<TheoremDefinition>>), ClickError> {
        // A cited premise is the held fact itself; only a written one is
        // lowered here.
        let resolved = match premises {
            SelectedTheoremPremises::Cited(cited) => cited
                .iter()
                .map(|premise| (premise.kernel.clone(), &premise.spelling))
                .collect::<Vec<_>>(),
            SelectedTheoremPremises::Written(written) => written
                .iter()
                .map(|premise| {
                    Ok((
                        self.lower_surface_proposition(premise, "selected theorem premise")?,
                        premise,
                    ))
                })
                .collect::<Result<Vec<_>, ClickError>>()?,
        };

        let mut explicit_premises = Vec::new();
        for (premise, surface) in &resolved {
            if !self.facts().listed_premise_available(premise, &[], false) {
                return Err(self.step_error(format!(
                    "the planned theorem application cites an unavailable exact premise: `{}`",
                    crate::surface::diagnostics::describe_click_proposition(surface)
                )));
            }
            // Citing a stated range cites both of its halves, exactly as in
            // the fixed-state checker.
            crate::surface::proof::theorem_application::cite_range_span_guards(
                premise,
                &mut explicit_premises,
                |guard| self.facts().exact_available_across_effects(guard, &[]),
            );
            if !explicit_premises.contains(premise) {
                explicit_premises.push(premise.clone());
            }
        }

        // The checker receives exactly the named premises, not the ambient
        // context. Its work is therefore independent of unrelated facts, and
        // it cannot silently search for an omitted theorem requirement.
        let state = ExecutionState::at_point(&context.theorem_context.point);
        let recorded_states = RecordedStates::new();
        let mut integer_values = context.theorem_context.integer_values.clone();
        let names = application.argument_names();
        let locals = self.local_integer_values();
        for name in &names {
            if let Some(value) = locals.get(name) {
                integer_values = integer_values.with_inserted(name.clone(), value.clone());
            }
        }
        let algebraic_values = self.theorem_algebraic_values(names);
        let application_context = TheoremApplicationContext {
            parameters: ParameterBinding::default(),
            values: &context.theorem_context.values,
            array_refs: &context.theorem_context.array_refs,
            algebraic_values: &algebraic_values,
            pre_state: &state,
            post_state: &state,
            result: None,
            recorded_states: &recorded_states,
            integer_values: &integer_values,
            pointer_element_widths: BTreeMap::new(),
        };

        // An explicit `using` list supplies both argument-domain evidence
        // and the theorem's premises; omitted guards cannot leak in from
        // the surrounding proof context.
        let lowering_assumptions =
            if crate::surface::proof::theorem_application::preparing_application() {
                self.facts()
                    .assumptions()
                    .clone()
                    .retaining_argument_obligations()
            } else {
                assumptions_from_propositions(&explicit_premises)
            };
        let (applied, generic_instance) = instantiate_theorem_application_with_assumptions(
            context.theorem_environment,
            application,
            context.claim_label.printed(),
            None,
            self.node.depth,
            &explicit_premises,
            &lowering_assumptions,
            &application_context,
            context.spec_definitions,
        )?;

        let mut facts = self.facts().clone();
        let mut added_facts = Vec::new();
        for fact in &applied {
            if !facts.contains(fact) {
                added_facts.push(fact.clone());
            }
            facts = facts.with_kernel_checked_fact(fact.clone());
        }
        Ok((
            self.checked_fact_transition(
                self.state().locals().clone(),
                facts,
                false,
                added_facts,
                applied,
            ),
            generic_instance,
        ))
    }

    pub(super) fn check_fixed_state_theorem(
        &self,
        view: &FixedStateOperationView<'_>,
        application: &TheoremApplication,
        surface_premises: SelectedTheoremPremises<'_>,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let algebraic_values = self.theorem_algebraic_values(application.argument_names());
        let checked = check_fixed_state_theorem_application(
            view.theorem_environment,
            application,
            surface_premises,
            view.claim_label,
            view.tactic_index,
            self.facts(),
            view.parameter_binding,
            view.fixed_state,
            &self.local_integer_values(),
            &algebraic_values,
            view.surface_propositions,
            view.effect_facts,
            view.spec_definitions,
        )?;
        Ok(self.checked_fact_transition(
            self.state().locals().clone(),
            checked.facts,
            false,
            checked.added_facts,
            checked.checked_facts,
        ))
    }

    pub(super) fn check_execution_theorem(
        &self,
        context: &ExecutionProofContext<'a>,
        application: &TheoremApplication,
        surface_premises: SelectedTheoremPremises<'_>,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("execution-frontier proof lost its semantic state"))?;
        let pre_state = context
            .old_reference_state(&execution.core.frontier, &execution.core.state)
            .clone();
        let algebraic_values = self.theorem_algebraic_values(application.argument_names());
        let checked = check_fixed_state_theorem_application(
            context.theorem_environment,
            application,
            surface_premises,
            context.claim_label.printed(),
            context.tactic_index,
            self.facts(),
            context.parameter_binding(),
            FixedStateFrame::new(
                &pre_state,
                &execution.core.state,
                None,
                &execution.presentation.recorded_states,
            ),
            &self.local_integer_values(),
            &algebraic_values,
            &execution.presentation.surface_propositions,
            &execution.core.effect_facts,
            context.spec_definitions,
        )?;
        Ok(self.checked_execution_transition(
            checked.facts,
            false,
            execution,
            checked.added_facts,
            checked.checked_facts,
        ))
    }

    pub(super) fn apply_let_satisfy(
        &self,
        binding: &ProofLetSatisfy,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        self.attach_opening(binding, &self.prepare_opening(binding)?)
    }

    pub(super) fn prepare_opening(
        &self,
        binding: &ProofLetSatisfy,
    ) -> Result<PreparedOpening, ClickError> {
        if binding.bindings.is_empty() {
            return Err(self.step_error("`obtain (...)` needs at least one binding"));
        }
        for (name, _) in &binding.bindings {
            if name == "result"
                || self.state().locals().values.contains_key(name)
                || self.state().locals().integer_values.get(name).is_some()
                || self.state().locals().algebraic_values.get(name).is_some()
                || match self.context.as_ref() {
                    ProofContext::Pure(context) => {
                        context.theorem_context.values.contains_key(name)
                            || context.theorem_context.integer_values.get(name).is_some()
                    }
                    ProofContext::FixedState(context) => {
                        context.fixed_state.state.locals().contains_name(name)
                            || context
                                .parameter_binding
                                .parameters
                                .iter()
                                .any(|parameter| parameter.name() == name)
                    }
                    ProofContext::Execution(context) => {
                        context
                            .parsed_function
                            .parameters()
                            .iter()
                            .any(|parameter| parameter.name() == name)
                            || self.execution().is_some_and(|execution| {
                                execution.core.state.locals().contains_name(name)
                            })
                    }
                }
            {
                return Err(self.step_error(format!("`{name}` is already in scope")));
            }
        }
        let source = self.lower_surface_proposition(&binding.proposition, "let-satisfy source")?;
        let (opened, opening) = self
            .state
            .open_exists_bindings(
                &source,
                binding.bindings.len(),
                Variable(self.state().locals().next_choice_variable),
            )
            .map_err(|error| match error {
                PropositionCloseError::IntegerChoiceSourceUnavailable => self
                    .step_error("required existential fact is not available")
                    .with_missing_tactic_requirement(
                        crate::surface::printing::authored_click_proposition(&binding.proposition),
                    ),
                PropositionCloseError::IntegerChoiceWrongSort => self.step_error(
                    "`obtain (...)` has more binders than the available existential, or an unsupported binder type",
                ),
                PropositionCloseError::IntegerChoiceFresheningExhausted => {
                    self.step_error("`obtain (...)` could not allocate fresh bindings")
                }
                _ => self.step_error("could not open the stated existential"),
            })?;
        Ok(PreparedOpening { opened, opening })
    }

    pub(super) fn attach_opening(
        &self,
        binding: &ProofLetSatisfy,
        prepared: &PreparedOpening,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let PreparedOpening { opened, opening } = prepared;
        let mut locals = self.state().locals().clone();
        let mut facts = self.facts().clone();
        let mut added = Vec::new();
        let mut checked = Vec::new();
        let first_opened = opened.first().cloned();
        for ((name, _), (fact, variable, sort)) in
            binding.bindings.iter().zip(opened.iter().cloned())
        {
            match sort {
                Sort::Integer => {
                    locals.set_integer_values(locals.integer_values.with_inserted(
                        name.clone(),
                        crate::kernel::SpecIntegerExpression::Term(
                            crate::kernel::IntegerTerm::var(variable).into(),
                        ),
                    ));
                }
                sort if sort.machine_integer_type().is_some() => {
                    locals.set_values(
                        locals.values.with_inserted(
                            name.clone(),
                            SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                sort.machine_integer_type()
                                    .unwrap()
                                    .symbolic_value(variable),
                            )),
                        ),
                    );
                }
                sort if sort.pointer_type().is_some() => {
                    locals.set_values(
                        locals.values.with_inserted(
                            name.clone(),
                            SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                sort.symbolic_pointer_value(variable)
                                    .expect("pointer choice sort"),
                            )),
                        ),
                    );
                }
                Sort::Algebraic(algebraic_type) => {
                    locals.set_values(
                        locals
                            .values
                            .with_inserted(name.clone(), SyntaxTerm::Binding(name.clone())),
                    );
                    locals.set_algebraic_values(locals.algebraic_values.with_inserted(
                        name.clone(),
                        crate::kernel::SpecAlgebraicExpression {
                            algebraic_type,
                            node: crate::kernel::SpecAlgebraicExpressionNode::Variable(variable),
                        },
                    ));
                }
                _ => unreachable!("kernel rejected unsupported existential sort"),
            }
            locals.next_choice_variable = variable.0.saturating_add(1);
            if !facts.contains_top_level(&fact) {
                added.push(fact.clone());
            }
            facts = facts
                .with_kernel_checked_fact(fact.clone())
                .with_reserved_variables([variable]);
            checked.push(fact);
        }
        // The opened body is spelled as written, under the names just bound,
        // for premise lookups; see `ProofLocals::surface_facts`.
        let mut written_body = Some(self.fact_spelling(&binding.proposition));
        let mut substitutions = BTreeMap::new();
        for (index, ((output, click_type), fact)) in
            binding.bindings.iter().zip(&checked).enumerate()
        {
            let mut range_body = None;
            written_body = match written_body {
                Some(SyntaxProposition::Exists { name, body, .. }) => {
                    if name.written() == Some(output) {
                        substitutions.remove(name);
                    } else {
                        let replacement = match click_type {
                            Some(ClickType::Program(_) | ClickType::CObjectPointer { .. }) => {
                                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                    output.clone().into(),
                                ))
                            }
                            _ => SyntaxTerm::Binding(output.clone()),
                        };
                        substitutions.insert(name.clone(), replacement);
                    }
                    Some(body.as_ref())
                }
                Some(SyntaxProposition::RangeAny {
                    start,
                    end,
                    item,
                    body,
                    ..
                }) => {
                    let error = |message| {
                        self.step_error(format!(
                            "could not spell the opened range existential: {message}"
                        ))
                    };
                    // The range binder scopes over the predicate, while the
                    // endpoints can reference binders opened earlier.
                    let start =
                        substitute_contract_expression(start, &substitutions).map_err(error)?;
                    let end = substitute_contract_expression(end, &substitutions).map_err(error)?;
                    let value = SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        output.clone().into(),
                    ));
                    substitutions.insert(item.clone(), value.clone());
                    let instance =
                        substitute_click_proposition(body, &substitutions).map_err(error)?;
                    range_body = Some(range_witness_body(start, end, value, instance));
                    Some(body.as_ref())
                }
                _ => None,
            };
            // Preserve each range's bounds as well as the innermost body.
            if range_body.is_none() && index + 1 < checked.len() {
                continue;
            }
            let renamed;
            let spelling = if let Some(spelling) = &range_body {
                Some(spelling)
            } else if substitutions.is_empty() {
                written_body
            } else {
                renamed = written_body
                    .and_then(|body| substitute_click_proposition(body, &substitutions).ok());
                renamed.as_ref()
            };
            if let Some(spelling) = spelling {
                let mut spelled = locals.surface_facts.clone();
                if spelled.record_lowering(spelling, fact).is_ok() {
                    locals.surface_facts = spelled;
                }
            }
        }
        let mut transition = self.checked_fact_transition(locals, facts, false, added, checked);
        if let Some(Obligation::FunctionOutcome(outcome)) = self.focused_obligation()
            && let Some(branch) = transition.branch.as_mut()
            && let Some(execution) = branch.state.execution.as_mut()
        {
            Arc::make_mut(execution)
                .core
                .record_return_opening(outcome.path_index, opening.clone());
        }
        // Every machine-integer witness projects as `int32` does: a C string's
        // `size_t` length is chosen the same way as an `int32` index.
        if let Some((chosen_body, variable, sort)) = first_opened
            && (sort.machine_integer_type().is_some() || matches!(sort, Sort::Pointer(_)))
            && let Some(projection) =
                self.build_existential_projection(binding, &chosen_body, variable, &sort)?
            && let Some(branch) = transition.branch.as_mut()
            && let Some(execution) = branch.state.execution.as_deref()
        {
            let mut execution = execution.clone();
            execution.presentation.existential_projection = Some(projection);
            branch.state.execution = Some(Arc::new(execution));
        }
        Ok(transition)
    }

    fn build_existential_projection(
        &self,
        binding: &ProofLetSatisfy,
        chosen_body: &Proposition,
        chosen_variable: Variable,
        sort: &Sort,
    ) -> Result<Option<ExistentialProjection>, ClickError> {
        let entry_selector = ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Function,
            kind: ProgramPointKind::Entry,
        });
        if !matches!(self.fact_spelling(&binding.proposition), SyntaxProposition::At { selector, .. } if *selector == entry_selector)
        {
            return Ok(None);
        }
        let Some(context) = self.execution_context() else {
            return Ok(None);
        };
        let Some(entry_state) = context.constants.function_entry_state.as_ref() else {
            return Ok(None);
        };
        let Some(view) = self
            .execution_proposition_fixed_state_view()
            .or_else(|| self.execution_frontier_fixed_state_view())
        else {
            return Ok(None);
        };
        let (name, _) = &binding.bindings[0];
        let chosen = match sort {
            sort if sort.machine_integer_type().is_some() => sort
                .machine_integer_type()
                .unwrap()
                .symbolic_value(chosen_variable),
            sort if sort.pointer_type().is_some() => sort
                .symbolic_pointer_value(chosen_variable)
                .expect("pointer choice sort"),
            _ => return Ok(None),
        };
        let bound_names = BTreeMap::from([(chosen_variable, SurfaceBinder::from(name))]);
        let mut pending = vec![(chosen_body.clone(), Vec::new())];
        let mut leaves = Vec::new();
        let mut work = 0usize;
        while let Some((proposition, path)) = pending.pop() {
            check_verification_deadline()?;
            work = work.saturating_add(1);
            if work > MAX_EXISTENTIAL_PROJECTION_WORK {
                return Err(self.step_error(
                    "opened existential body is too large to retain a bounded source projection",
                ));
            }
            match proposition {
                Proposition::And(left, right) => {
                    let mut right_path = path.clone();
                    right_path.push(1);
                    pending.push((*right, right_path));
                    let mut left_path = path;
                    left_path.push(0);
                    pending.push((*left, left_path));
                }
                leaf => {
                    let Some(surface) = crate::surface::proof::surface_synthesis::synthesize_source_projection_proposition_with_bound_variable_names(
                        &leaf,
                        view.parameter_binding,
                        entry_state,
                        &bound_names,
                    ) else {
                        continue;
                    };
                    let surface = surface_at_program_point(&surface, &entry_selector)?;
                    let validation_surface = substitute_click_proposition(
                        &surface,
                        &BTreeMap::from([(
                            name.clone(),
                            SyntaxTerm::ProgramExpression(ProgramExpression::value(chosen.clone())),
                        )]),
                    )
                    .map_err(|message| self.step_error(message))?;
                    let lowered = lower_fixed_state_proposition_with_assumptions(
                        &validation_surface,
                        self.facts().assumptions(),
                        view.parameter_binding,
                        FixedStateFrame::new(
                            view.fixed_state.pre_state,
                            view.fixed_state.pre_state,
                            None,
                            view.fixed_state.recorded_states,
                        ),
                        view.spec_definitions,
                    )
                    .map_err(|message| self.step_error(message))?;
                    // A quantified leaf re-lowers with fresh binders, so it
                    // is the same proposition up to alpha-renaming.
                    if lowered == leaf
                        || crate::kernel::proof::propositions_are_alpha_equal(&lowered, &leaf)
                    {
                        leaves.push(ExistentialProjectionLeaf {
                            connective_path: path,
                            surface,
                            kernel: leaf,
                        });
                    }
                }
            }
        }
        Ok((!leaves.is_empty()).then_some(ExistentialProjection {
            chosen_body: chosen_body.clone(),
            chosen_name: name.clone(),
            chosen_variable,
            source_memory_state: crate::kernel::MemoryStateIdentity::of(entry_state.memory()),
            leaves,
        }))
    }

    pub(super) fn apply_fixed_state_witness(
        &self,
        witness: &ProofWitness,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if matches!(self.context.as_ref(), ProofContext::Pure(_)) {
            let goal =
                self.proposition_goal("`witness` requires an existential proposition goal")?;
            if !matches!(goal, Proposition::Exists { .. }) {
                return Err(self.step_error("`witness` requires an existential proposition goal"));
            }
            return match goal {
                Proposition::Exists {
                    sort: Sort::Algebraic(_),
                    ..
                } => self.apply_pure_algebraic_witness(witness),
                Proposition::Exists {
                    sort: Sort::ProgramInteger(_) | Sort::Pointer(_),
                    ..
                } => self.apply_pure_machine_witness(witness),
                Proposition::Exists {
                    sort: Sort::Integer,
                    ..
                } => self.apply_pure_integer_witness(witness),
                _ => {
                    Err(self.step_error("`witness` does not support this existential binder type"))
                }
            };
        }
        let view = match self.context.as_ref() {
            ProofContext::FixedState(context) => self.fixed_state_operation_view(context),
            // A witness refinement on a judgment stated at a function
            // outcome reads the outcome's result-aware data.
            ProofContext::Execution(_) if self.focused_outcome_data().is_some() => self
                .outcome_fixed_state_view()
                .expect("a focused outcome judgment resolves its fixed-state view"),
            ProofContext::Execution(_) => self
                .execution_proposition_fixed_state_view()
                .ok_or_else(|| {
                    self.step_error("`witness` requires a fixed-state proposition proof")
                })?,
            _ => return Err(self.step_error("`witness` requires a fixed-state proposition proof")),
        };
        let goal = self
            .proposition_goal("`witness` requires a proposition goal")?
            .clone();

        let checked_witness = ProofWitness::single(
            self.substitute_fixed_state_locals_in_expression(witness.value())?,
        );
        if let Proposition::Exists {
            name: _,
            var,
            sort: Sort::Algebraic(algebraic_type),
            body,
        } = &goal
        {
            let value = self.capture_algebraic_value_at(checked_witness.value(), view)?;
            if &value.algebraic_type != algebraic_type {
                return Err(self.step_error("algebraic witness has the wrong datatype"));
            }
            let proposition =
                crate::kernel::reasoning::substitute_algebraic_variable_in_proposition(
                    body, **var, &value,
                );
            let context = self.refined_branch_state(self.facts().clone());
            return Ok(CheckedFocusedTransition::replacing(
                self.state().locals().clone(),
                Some(self.refined_proposition(context, proposition, true)),
                Vec::new(),
                Vec::new(),
            ));
        }
        let values = parameter_values(view.parameter_binding)
            .map_err(|error| self.step_error(error.message))?;
        let array_refs = array_refs_for_parameters(
            view.parameter_binding.parameters,
            &values,
            &view.fixed_state.state.program_point(),
        );
        let (values, array_refs) =
            contract_environment_at_state(&values, &array_refs, view.fixed_state.state);
        let value = evaluate_witness_tactic_value(
            &checked_witness,
            view.claim_label,
            0,
            view.tactic_index,
            ContractEnvironment::new(&values, &array_refs),
            view.fixed_state.pre_state,
            view.fixed_state.state,
            view.fixed_state.result,
            self.facts().assumptions(),
            view.spec_definitions,
            view.fixed_state.recorded_states,
        )?;
        let bounded = super::bounded_existential(&goal);
        let goal =
            apply_witness_tactic(value, goal, bounded, view.claim_label, 0, view.tactic_index)?;
        let context = self.refined_branch_state(self.facts().clone());
        Ok(CheckedFocusedTransition::replacing(
            self.state().locals().clone(),
            Some(self.refined_proposition(context, goal, true)),
            Vec::new(),
            Vec::new(),
        ))
    }

    fn evaluate_theorem_program_value<'n>(
        &self,
        context: &PureProofContext<'_>,
        expression: &SyntaxTerm,
        names: impl Iterator<Item = &'n String> + Clone,
    ) -> Result<crate::kernel::ExecutionValue, String> {
        let values = names
            .clone()
            .filter_map(|name| {
                context
                    .theorem_context
                    .values
                    .get_retained(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let arrays = names
            .clone()
            .filter_map(|name| {
                context
                    .theorem_context
                    .array_refs
                    .get(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let algebraic_values = names
            .filter_map(|name| {
                self.known_algebraic_value(name)
                    .cloned()
                    .or_else(|| {
                        self.structural_induction_setup()?
                            .algebraic_values
                            .get(name)
                            .cloned()
                    })
                    .map(|value| (name.clone(), value))
            })
            .collect();
        let state = ExecutionState::at_point(&context.theorem_context.point);
        evaluate_fixed_state_program_value(
            expression,
            self.facts().assumptions(),
            ContractEnvironment::new(&values, &arrays),
            algebraic_values,
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            context.spec_definitions,
            &BTreeSet::new(),
        )
    }

    fn apply_pure_machine_witness(
        &self,
        witness: &ProofWitness,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            unreachable!()
        };
        let goal = self
            .proposition_goal("`witness` requires a proposition goal")?
            .clone();
        let checked_witness = ProofWitness::single(
            self.substitute_fixed_state_locals_in_expression(witness.value())?,
        );
        let integer_bindings = &context.theorem_context.integer_values;
        let non_machine_type = match checked_witness.value() {
            SyntaxTerm::Binding(name)
                if integer_bindings.get(name).is_some()
                    || self.local_integer_values().get(name).is_some() =>
            {
                Some("Integer".to_owned())
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name @ crate::kernel::BindingName::Generated(_),
            )) if integer_bindings.get(name).is_some()
                || self.local_integer_values().get(name).is_some() =>
            {
                Some("Integer".to_owned())
            }
            SyntaxTerm::AlgebraicVariable { algebraic_type, .. }
            | SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
                Some(crate::surface::validation::describe_click_type(
                    &ClickType::Algebraic(algebraic_type.clone()),
                ))
            }
            _ => None,
        };
        if let Some(actual) = non_machine_type {
            let expected = match &goal {
                Proposition::Exists { sort, .. } if sort.machine_integer_type().is_some() => {
                    sort.machine_integer_type().unwrap().program_type()
                }
                Proposition::Exists {
                    sort: Sort::Pointer(domain),
                    ..
                } => domain.program_type(),
                _ => unreachable!("pure machine witness dispatch requires a C binder"),
            };
            return Err(self.step_error(format!(
                "witness `{}` has the wrong type: expected {}, got {actual}",
                match &goal {
                    Proposition::Exists { name, .. } => name.as_str(),
                    _ => unreachable!(),
                },
                describe_interface_type(
                    crate::surface::generics::interface_type_from_program_type(expected)
                ),
            )));
        }
        // Capture only the written value using the theorem's retained memory
        // and lexical bindings, then use the same typed instantiation as a
        // fixed-state witness. No assumption or proof of the body is added.
        let names = contract_expression_referenced_names(checked_witness.value());
        let value = self
            .evaluate_theorem_program_value(context, checked_witness.value(), names.iter())
            .map_err(|message| {
                self.step_error(format!("could not evaluate witness value: {message}"))
            })?;
        let bounded = super::bounded_existential(&goal);
        let proposition = apply_witness_tactic(
            value,
            goal,
            bounded,
            self.claim_label().printed(),
            0,
            self.certificate().steps().len(),
        )
        .map_err(|error| self.attach_step_diagnostic(error))?;
        let branch = self.refined_branch_state(self.facts().clone());
        Ok(CheckedFocusedTransition::replacing(
            self.state().locals().clone(),
            Some(self.refined_proposition(branch, proposition, true)),
            Vec::new(),
            Vec::new(),
        ))
    }

    fn apply_pure_integer_witness(
        &self,
        witness: &ProofWitness,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let goal = self
            .proposition_goal("`witness` requires a proposition goal")?
            .clone();
        let Proposition::Exists {
            name: _,
            var,
            sort: Sort::Integer,
            body,
        } = goal
        else {
            return Err(self.step_error("`witness` requires an Integer existential proposition"));
        };
        let value = self.capture_pure_integer_witness(witness.value())?;
        let proposition = crate::kernel::substitute_shared_integer_variable_in_pure_proposition(
            &body, *var, &value,
        )
        .map_err(|error| self.step_error(format!("could not apply Integer witness: {error}")))?;
        let context = self.refined_branch_state(self.facts().clone());
        Ok(CheckedFocusedTransition::replacing(
            self.state().locals().clone(),
            Some(self.refined_proposition(context, proposition, true)),
            Vec::new(),
            Vec::new(),
        ))
    }

    fn apply_pure_algebraic_witness(
        &self,
        witness: &ProofWitness,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let goal = self
            .proposition_goal("`witness` requires a proposition goal")?
            .clone();
        let Proposition::Exists {
            name: _,
            var,
            sort: Sort::Algebraic(algebraic_type),
            body,
        } = goal
        else {
            return Err(self.step_error(
                "pure algebraic `witness` requires an algebraic existential proposition",
            ));
        };
        let value = self.capture_pure_algebraic_value(witness.value())?;
        if value.algebraic_type != algebraic_type {
            return Err(self.step_error("algebraic witness has the wrong datatype"));
        }
        let proposition = crate::kernel::reasoning::substitute_algebraic_variable_in_proposition(
            &body, *var, &value,
        );
        let context = self.refined_branch_state(self.facts().clone());
        Ok(CheckedFocusedTransition::replacing(
            self.state().locals().clone(),
            Some(self.refined_proposition(context, proposition, true)),
            Vec::new(),
            Vec::new(),
        ))
    }

    fn capture_algebraic_value_at(
        &self,
        expression: &SyntaxTerm,
        view: FixedStateOperationView<'_>,
    ) -> Result<crate::kernel::AlgebraicTerm, ClickError> {
        let values = parameter_values(view.parameter_binding)
            .map_err(|error| self.step_error(error.message))?;
        let array_refs = array_refs_for_parameters(
            view.parameter_binding.parameters,
            &values,
            &view.fixed_state.state.program_point(),
        );
        let (values, array_refs) =
            contract_environment_at_state(&values, &array_refs, view.fixed_state.state);
        let names = contract_expression_referenced_names(expression);
        let algebraic_values = names
            .into_iter()
            .filter_map(|name| {
                self.known_algebraic_value(&name)
                    .cloned()
                    .map(|value| (name, value))
            })
            .collect();
        capture_fixed_state_algebraic_value(
            expression,
            self.facts().assumptions(),
            ContractEnvironment::new(&values, &array_refs),
            algebraic_values,
            &self.local_integer_values(),
            view.fixed_state,
            view.spec_definitions,
        )
        .map_err(|message| self.step_error(format!("could not capture algebraic value: {message}")))
    }

    pub(super) fn capture_pure_algebraic_value(
        &self,
        expression: &SyntaxTerm,
    ) -> Result<crate::kernel::AlgebraicTerm, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            unreachable!()
        };
        let expression = self.substitute_fixed_state_locals_in_expression(expression)?;
        let mut names = BTreeSet::new();
        collect_contract_expression_referenced_names(&expression, &mut names);
        let values: ProgramValueBindings = names
            .iter()
            .filter_map(|name| {
                context
                    .theorem_context
                    .values
                    .get_retained(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let arrays: BTreeMap<_, _> = names
            .iter()
            .filter_map(|name| {
                context
                    .theorem_context
                    .array_refs
                    .get(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let state = ExecutionState::at_point(&context.theorem_context.point);
        let algebraic_values = names
            .iter()
            .filter_map(|name| {
                self.known_algebraic_value(name)
                    .cloned()
                    .or_else(|| {
                        self.structural_induction_setup()?
                            .algebraic_values
                            .get(name)
                            .cloned()
                    })
                    .map(|value| (name.clone(), value))
            })
            .collect();
        let mut integers = context.theorem_context.integer_values.clone();
        for name in &names {
            if let Some(value) = self.state().locals().integer_values.get(name) {
                integers = integers.with_inserted(name.clone(), value.clone());
            }
        }
        capture_fixed_state_algebraic_value(
            &expression,
            self.facts().assumptions(),
            ContractEnvironment::new(&values, &arrays),
            algebraic_values,
            &integers,
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            context.spec_definitions,
        )
        .map_err(|message| self.step_error(format!("could not capture algebraic value: {message}")))
    }

    fn capture_pure_integer_witness(
        &self,
        expression: &SyntaxTerm,
    ) -> Result<crate::kernel::SharedIntegerTerm, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            unreachable!()
        };
        let expression = self.substitute_fixed_state_locals_in_expression(expression)?;
        let expression = &expression;
        let mut names = BTreeSet::new();
        collect_contract_expression_referenced_names(expression, &mut names);
        let mut integers = context.theorem_context.integer_values.clone();
        for name in &names {
            if let Some(value) = self.state().locals().integer_values.get(name) {
                integers = integers.with_inserted(name.clone(), value.clone());
            }
        }
        let promoted = crate::surface::proof::surface_lowering::promote_integer_expression(
            expression,
            &integers,
            &PersistentBinderMap::default(),
        );
        if let Ok(crate::kernel::SpecIntegerExpression::Term(value)) =
            crate::surface::lowering::lower_contract_integer_to_spec(&promoted, &integers)
        {
            return Ok(crate::kernel::SharedIntegerTerm::clone(&value));
        }
        let values: ProgramValueBindings = names
            .iter()
            .filter_map(|name| {
                context
                    .theorem_context
                    .values
                    .get_retained(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let algebraic = names
            .iter()
            .filter_map(|name| {
                self.structural_induction_setup()?
                    .algebraic_values
                    .get(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let arrays: BTreeMap<_, _> = names
            .iter()
            .filter_map(|name| {
                context
                    .theorem_context
                    .array_refs
                    .get(name)
                    .map(|value| (name.clone(), value.clone()))
            })
            .collect();
        let state = ExecutionState::at_point(&context.theorem_context.point);
        let states = crate::surface::proof::fixed_state_proofs::FixedStateLowering::new(
            ContractEnvironment::new(&values, &arrays),
            &state,
            &state,
            None,
        );
        let spec = crate::surface::lowering::elaborate_fixed_state_proposition_with_algebraic_and_integer_values(
            &SyntaxProposition::Comparison { left: promoted, operator: ComparisonOperator::Equal, right: SyntaxTerm::IntegerLiteral("0".into()) },
            states.element_types, BTreeMap::new(), &states.entry_state, &states.lowering_state, states.entry_values, states.current_values,
            algebraic, &integers, None, &RecordedStates::new(),
            context.spec_definitions, BTreeSet::new(),
            BTreeMap::new(), Default::default(), None,).map_err(|message| self.step_error(format!("could not lower Integer witness: {message}")))?;
        let crate::kernel::SpecProposition::IntegerComparison { left, .. } = spec else {
            return Err(self.step_error("witness must be an Integer expression"));
        };
        crate::kernel::capture_spec_integer_value(
            &states.lowering_state,
            &left,
            Some(&states.entry_state),
            self.facts().assumptions(),
        )
        .map_err(|refusal| {
            let message =
                crate::surface::proof_diagnostics::render::describe_spec_capture_refusal(&refusal);
            self.step_error(format!("could not capture Integer witness: {message}"))
        })
    }

    /// Capture only the written argument in the current proof context. Pure
    /// proofs use their retained theorem memory and bindings, without creating
    /// a fixed-state proof or rebuilding an assumption context.
    fn capture_instantiate_argument(
        &self,
        argument: &SyntaxTerm,
        binder: &Sort,
    ) -> Result<InstanceArgument, ClickError> {
        if *binder == Sort::Integer {
            return self
                .capture_instantiate_integer_argument(argument)
                .map(InstanceArgument::Integer);
        }
        if let Sort::Algebraic(_) = binder {
            let value = if matches!(self.context.as_ref(), ProofContext::Pure(_)) {
                self.capture_pure_algebraic_value(argument)?
            } else {
                let argument = self.substitute_fixed_state_locals_in_expression(argument)?;
                self.capture_algebraic_value_at(&argument, self.instantiate_operation_view()?)?
            };
            return Ok(InstanceArgument::Algebraic(value));
        }
        let value = self.capture_program_argument(argument)?;
        if let Some(format) = binder.machine_integer_type() {
            if value.program_type() != format.program_type() {
                return Err(self.step_error(format!(
                    "`instantiate` argument did not evaluate to {}",
                    format.name()
                )));
            }
            return Ok(InstanceArgument::Machine(value));
        }
        match binder {
            Sort::Pointer(_) => value
                .pointer()
                .cloned()
                .map(InstanceArgument::Pointer)
                .ok_or_else(|| {
                    self.step_error("`instantiate` argument did not evaluate to a pointer")
                }),
            _ => Err(self.step_error("`instantiate` does not support this binder type")),
        }
    }

    /// Capture the selected scalar or pointer at the point used by explicit instantiation.
    pub(in crate::surface::proof) fn capture_program_argument(
        &self,
        written_argument: &SyntaxTerm,
    ) -> Result<StoredProgramValue, ClickError> {
        let argument = self.substitute_fixed_state_locals_in_expression(written_argument)?;
        let value = if let ProofContext::Pure(context) = self.context.as_ref() {
            let mut binders = BinderSet::new();
            collect_contract_expression_referenced_binders(&argument, &mut binders);
            let mut names = Vec::new();
            for binder in binders {
                if self.local_integer_values().get(&binder).is_some()
                    || context
                        .theorem_context
                        .integer_values
                        .get(&binder)
                        .is_some()
                {
                    let name = binder.written().map_or_else(
                        || {
                            crate::surface::diagnostics::describe_contract_expression(
                                written_argument,
                            )
                        },
                        str::to_owned,
                    );
                    return Err(self.step_error(format!(
                        "expected a program value; `{name}` is an Integer binding"
                    )));
                }
                if let SurfaceBinder::Written(name) = binder {
                    names.push(name);
                }
            }
            self.evaluate_theorem_program_value(context, &argument, names.iter())
        } else {
            let view = self.instantiate_operation_view()?;
            let parameter_values = parameter_values(view.parameter_binding)
                .map_err(|error| self.step_error(error.message))?;
            let array_refs = array_refs_for_parameters(
                view.parameter_binding.parameters,
                &parameter_values,
                &view.fixed_state.state.program_point(),
            );
            let (values, array_refs) = contract_environment_at_state(
                &parameter_values,
                &array_refs,
                view.fixed_state.state,
            );
            let algebraic_values = contract_expression_referenced_names(&argument)
                .into_iter()
                .filter_map(|name| {
                    self.known_algebraic_value(&name)
                        .cloned()
                        .map(|value| (name, value))
                })
                .collect();
            evaluate_fixed_state_program_value(
                &argument,
                self.facts().assumptions(),
                ContractEnvironment::new(&values, &array_refs),
                algebraic_values,
                view.fixed_state,
                view.spec_definitions,
                &BTreeSet::new(),
            )
        }
        .map_err(|message| {
            self.step_error(format!(
                "could not evaluate `instantiate` argument: {message}"
            ))
        })?;
        Ok(value.into())
    }

    fn instantiate_operation_view(&self) -> Result<FixedStateOperationView<'_>, ClickError> {
        Ok(match self.context.as_ref() {
            ProofContext::FixedState(context) => self.fixed_state_operation_view(context),
            ProofContext::Execution(_) if self.focused_outcome_data().is_some() => self
                .outcome_fixed_state_view()
                .expect("a focused outcome judgment resolves its fixed-state view"),
            ProofContext::Execution(_) => self
                .execution_proposition_fixed_state_view()
                .or_else(|| self.execution_frontier_fixed_state_view())
                .ok_or_else(|| {
                    self.step_error(
                        "`instantiate` requires a proposition proof or execution frontier",
                    )
                })?,
            ProofContext::Pure(_) => unreachable!("handled above"),
        })
    }

    /// An `Integer` binder's argument, captured as a mathematical value in
    /// the current proof context: the theorem's and the proof's `Integer`
    /// bindings in a pure proof, the fixed-state environment otherwise.
    pub(in crate::surface::proof) fn capture_instantiate_integer_argument(
        &self,
        argument: &SyntaxTerm,
    ) -> Result<crate::kernel::SharedIntegerTerm, ClickError> {
        if matches!(self.context.as_ref(), ProofContext::Pure(_)) {
            return self.capture_pure_integer_witness(argument);
        }
        let argument = self.substitute_fixed_state_locals_in_expression(argument)?;
        let view = self.instantiate_operation_view()?;
        let parameter_values = parameter_values(view.parameter_binding)
            .map_err(|error| self.step_error(error.message))?;
        let array_refs = array_refs_for_parameters(
            view.parameter_binding.parameters,
            &parameter_values,
            &view.fixed_state.state.program_point(),
        );
        let (values, array_refs) =
            contract_environment_at_state(&parameter_values, &array_refs, view.fixed_state.state);
        capture_fixed_state_integer_expression(
            &argument,
            &self.local_integer_values(),
            self.facts().assumptions(),
            ContractEnvironment::new(&values, &array_refs).with_parameters(view.parameter_binding),
            view.fixed_state,
            view.spec_definitions,
        )
        .map_err(|message| {
            self.step_error(format!(
                "could not capture `instantiate` argument: {message}"
            ))
        })
    }

    pub(super) fn apply_fixed_state_instantiate(
        &self,
        source: &SyntaxProposition,
        arguments: &[SyntaxTerm],
    ) -> Result<KernelProofHandle, ClickError> {
        let Some((first, remaining)) = arguments.split_first() else {
            return Err(self.step_error("`instantiate` requires at least one value"));
        };
        let surface = self.substitute_fixed_state_locals_in_proposition(source)?;
        let quantified =
            self.lower_cited_surface_proposition(&surface, "`instantiate` quantified fact")?;
        let (mut state, mut residual, mut written) = self.instantiate_one(
            source,
            quantified,
            Some(self.fact_spelling(&surface)),
            first,
            0,
        )?;
        if remaining.is_empty() {
            return Ok(state);
        }

        // Each intermediate instance is available to check the next value.
        // Keep the fact deltas from every supplied argument.
        let mut added = state.state().added_facts().to_vec();
        let mut binder = self.fact_spelling(&surface);
        let mut guard_count = 0;
        for (index, argument) in remaining.iter().enumerate() {
            binder = match binder {
                SyntaxProposition::RangeAll { body, .. } => {
                    guard_count += 1;
                    body
                }
                SyntaxProposition::ForAll { body, .. } => body,
                _ => binder,
            };
            if !matches!(residual, Proposition::ForAll { .. }) && guard_count == 0 {
                return Err(self.step_error(format!(
                    "`instantiate` argument {} has no remaining universal binder",
                    index + 2,
                )));
            }
            let proof = self.with_kernel_state(state);
            (state, residual, written) =
                proof.instantiate_one(source, residual, written.as_ref(), argument, guard_count)?;
            added.extend_from_slice(state.state().added_facts());
        }
        Ok(state.with_fact_deltas(added.clone(), added))
    }

    fn instantiate_one(
        &self,
        source: &SyntaxProposition,
        quantified: Proposition,
        surface: Option<&SyntaxProposition>,
        argument: &SyntaxTerm,
        guard_count: usize,
    ) -> Result<(KernelProofHandle, Proposition, Option<SyntaxProposition>), ClickError> {
        let mut universal = &quantified;
        for _ in 0..guard_count {
            let Proposition::Implies(_, body) = universal else {
                return Err(self.step_error("`instantiate` requires a guarded universal"));
            };
            universal = body;
        }
        let Proposition::ForAll { sort, .. } = universal else {
            return Err(self.step_error("`instantiate` requires a universally quantified fact"));
        };
        let source_instance = match surface {
            Some(SyntaxProposition::ForAll { name, body, .. })
                if self.is_fixed_state_frontier() =>
            {
                substitute_click_proposition(
                    body,
                    &BTreeMap::from([(name.clone(), argument.clone())]),
                )
                .ok()
            }
            _ => None,
        };
        let argument = self.capture_instantiate_argument(argument, sort)?;
        // Freeze the evaluated argument so `old`/`at` inside the quantified
        // body cannot reinterpret a source memory expression at another point.
        // Only captured program values have a frozen surface spelling. All
        // argument types retain their checked kernel instance.
        let surface_argument = match &argument {
            InstanceArgument::Machine(value) => Some(SyntaxTerm::ProgramExpression(
                ProgramExpression::value(value.clone()),
            )),
            InstanceArgument::Pointer(pointer) => Some(SyntaxTerm::ProgramExpression(
                ProgramExpression::value(ProgramValue::Pointer(pointer.clone())),
            )),
            InstanceArgument::Integer(_) | InstanceArgument::Algebraic(_) => None,
        };

        let (checked, conclusion) = self
            .state
            .apply_instantiate(quantified, argument, guard_count)
            .map_err(|error| match error {
                PropositionCloseError::NotProposition => {
                    self.step_error("`instantiate` requires an open proof branch")
                }
                PropositionCloseError::InstantiateQuantifiedUnavailable => {
                    self.step_error(format!(
                        "`instantiate` quantified fact is not exactly available: {}",
                        describe_click_proposition(source)
                    ))
                }
                PropositionCloseError::InstantiateInvalid(message) => self.step_error(format!(
                    "`instantiate` failed: {}",
                    format_forall_instantiation_error(message, &|missing| {
                        self.render_diagnostic_proposition(missing)
                    })
                )),
                _ => unreachable!("kernel returned an unrelated instantiate error"),
            })?;
        let keeps_spelling = matches!(self.context.as_ref(), ProofContext::FixedState(_))
            || self.focused_outcome_data().is_some();
        let written = match (surface, surface_argument) {
            (Some(SyntaxProposition::ForAll { name, body, .. }), Some(argument))
                if keeps_spelling =>
            {
                substitute_click_proposition(body, &BTreeMap::from([(name.clone(), argument)])).ok()
            }
            _ => None,
        };
        // Keep the kernel-checked conclusion's spelling in the same immutable
        // proof scope. This index supplies no fact and is optional when the
        // written shape cannot be recorded.
        if checked.state().checked_facts().is_empty()
            || (written.is_none() && source_instance.is_none())
        {
            return Ok((checked, conclusion, written));
        }
        let mut locals = checked.state().locals().clone();
        let mut kernel = &conclusion;
        let mut source = source_instance.as_ref();
        if let Some(mut surface) = written.as_ref() {
            let facts = &checked
                .state()
                .open_branches()
                .get(checked.focused_branch())
                .expect("instantiation retains its open branch")
                .state
                .facts;
            // The full instance stays available. The rewrite cache keeps
            // its most specific consequence once propagation has reached it.
            while let (
                SyntaxProposition::Implies(_, next_surface),
                Proposition::Implies(_, next_kernel),
            ) = (surface, kernel)
            {
                if !facts.pure_known_available(next_kernel) {
                    break;
                }
                surface = next_surface;
                kernel = next_kernel;
                source = match source {
                    Some(SyntaxProposition::Implies(_, consequent)) => Some(consequent.as_ref()),
                    _ => None,
                };
            }
            let _ = locals.checked_lowerings.record_lowering(surface, kernel);
        }
        // A joining arm needs a spelling it can lower in its parent.
        // The frozen term above may contain values scoped to this arm.
        if let Some(source) = source
            && self
                .lower_proposition_spelling(source)
                .is_ok_and(|lowered| {
                    crate::kernel::proof::propositions_are_alpha_equal(&lowered, kernel)
                })
        {
            locals.surface_facts.record_lowering(source, kernel)?;
        }
        Ok((checked.with_locals(locals), conclusion, written))
    }

    pub(super) fn apply_rewrite(
        &self,
        surface_equality: &SyntaxProposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        match self.context.as_ref() {
            ProofContext::Pure(_) => self.apply_pure_rewrite(surface_equality),
            ProofContext::FixedState(context) => self.apply_fixed_state_rewrite(
                &self.fixed_state_operation_view(context),
                surface_equality,
            ),
            ProofContext::Execution(_) if self.focused_outcome_data().is_some() => {
                let view = self
                    .outcome_fixed_state_view()
                    .expect("a focused outcome judgment resolves its fixed-state view");
                self.apply_fixed_state_rewrite(&view, surface_equality)
            }
            // A nested execution `have` is still a proposition proof. It
            // borrows the execution context only for lowering; its scope join
            // restores the exact outer frontier after this checked rewrite.
            ProofContext::Execution(_) if self.goal().is_some() => {
                self.apply_pure_rewrite(surface_equality)
            }
            ProofContext::Execution(_) => {
                Err(self.step_error("`rewrite` requires a proposition proof"))
            }
        }
    }

    /// `rewrite` by an equality the caller holds as a checked fact: the
    /// kernel equality is used as cited, oriented as its spelling is, and the
    /// spelling is recorded without being lowered again.
    pub(super) fn apply_cited_rewrite_transition(
        &self,
        surface_equality: &SyntaxProposition,
        kernel_equality: &Proposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let goal = Box::new(
            self.proposition_goal("`rewrite` requires a proposition goal")?
                .clone(),
        );
        let equality = Box::new(kernel_equality.clone());
        let view = match self.context.as_ref() {
            ProofContext::FixedState(context) => Some(self.fixed_state_operation_view(context)),
            ProofContext::Execution(_) if self.focused_outcome_data().is_some() => Some(
                self.outcome_fixed_state_view()
                    .expect("a focused outcome judgment resolves its fixed-state view"),
            ),
            _ => None,
        };
        match view {
            Some(view) => self.finish_rewrite(goal, equality, surface_equality, || {
                let (mut parameters, mut arguments) =
                    crate::surface::diagnostics::local_naming_tables(view.fixed_state.state);
                parameters.extend(view.parameter_binding.parameters.iter().cloned());
                arguments.extend(view.parameter_binding.arguments.iter().cloned());
                (parameters, arguments)
            }),
            None => self.finish_rewrite(goal, equality, surface_equality, || {
                self.diagnostic_naming_tables()
            }),
        }
    }

    // Keep lowering's large proposition temporaries out of the common rewrite
    // dispatcher frame; the expansion small-stack test pins this boundary.
    #[inline(never)]
    pub(super) fn apply_pure_rewrite(
        &self,
        surface_equality: &SyntaxProposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let goal = Box::new(
            self.proposition_goal("`rewrite` requires a proposition goal")?
                .clone(),
        );
        // The equality's direction is the order the tactic wrote it in.
        let equality = Box::new(crate::kernel::KernelTerm::with_written_address_order(
            || self.lower_cited_surface_proposition(surface_equality, "`rewrite` equality"),
        )?);
        self.finish_rewrite(goal, equality, surface_equality, || {
            self.diagnostic_naming_tables()
        })
    }

    /// The names a diagnostic spells this proof's lowered terms with: a pure
    /// theorem's parameters, or the locals of the execution state a nested
    /// `have` reads, so a refusal never prints a kernel variable where the
    /// reader wrote a name.
    /// [`Self::diagnostic_naming_tables`], deferred to rendering when the
    /// proof's parameter binding shares its lists.
    pub(in crate::surface::proof) fn diagnostic_naming(&self) -> super::DiagnosticNaming {
        let deferred = |state: &ExecutionState, binding: ParameterBinding<'_>| {
            binding.naming.map(|naming| {
                super::DiagnosticNaming::LocalsThenParameters(state.clone(), naming.clone())
            })
        };
        let deferred = match self.context.as_ref() {
            ProofContext::Pure(_) => None,
            ProofContext::FixedState(context) => {
                deferred(context.fixed_state.state, context.parameter_binding)
            }
            ProofContext::Execution(context) => self
                .execution()
                .and_then(|execution| deferred(&execution.core.state, context.parameter_binding())),
        };
        deferred.unwrap_or_else(|| {
            let (names, values) = self.diagnostic_naming_tables();
            super::DiagnosticNaming::Tables(names, values)
        })
    }

    pub(in crate::surface::proof) fn diagnostic_naming_tables(
        &self,
    ) -> (
        Vec<crate::languages::interface::ImportedParameter>,
        Vec<ProgramExpression>,
    ) {
        // The state's locals first, then the entry parameters: a local names
        // the value it holds here, and a parameter the value it was entered
        // with, and either may be what a lowered term reads.
        let with_locals = |state: &ExecutionState,
                           parameters: &[crate::languages::interface::ImportedParameter],
                           arguments: &[ProgramExpression]| {
            let (mut names, mut values) = crate::surface::diagnostics::local_naming_tables(state);
            names.extend(parameters.iter().cloned());
            values.extend(arguments.iter().cloned());
            (names, values)
        };
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                crate::surface::diagnostics::value_naming_tables(&context.theorem_context.values)
            }
            ProofContext::FixedState(context) => with_locals(
                context.fixed_state.state,
                context.parameter_binding.parameters,
                context.parameter_binding.arguments,
            ),
            ProofContext::Execution(context) => match self.execution() {
                Some(execution) => with_locals(
                    &execution.core.state,
                    context.parsed_function.parameters(),
                    context.arguments,
                ),
                None => (
                    context.parsed_function.parameters().to_vec(),
                    context.arguments.to_vec(),
                ),
            },
        }
    }

    // Keep fixed-state lowering and unfold temporaries out of the common rewrite
    // dispatcher frame; the expansion small-stack test pins this boundary.
    #[inline(never)]
    pub(super) fn apply_fixed_state_rewrite(
        &self,
        view: &FixedStateOperationView<'_>,
        surface_equality: &SyntaxProposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let goal = Box::new(Proposition::clone(
            self.proposition_goal("`rewrite` requires a proposition goal")?,
        ));
        let lookup = |map: &SurfacePropositionMap, surface: &SyntaxProposition| {
            map.available_kernel_matching(surface, |kernel| {
                self.facts().materialization_available(kernel)
            })
            .map(|kernel| Box::new(kernel.clone()))
            .or_else(|| {
                let reverse = reverse_surface_equality(surface)?;
                let kernel = map.available_kernel_matching(&reverse, |kernel| {
                    self.facts().materialization_available(kernel)
                })?;
                reverse_kernel_equality(kernel.clone()).map(Box::new)
            })
        };
        // Authored spellings keep their existing precedence and remain the
        // spelling used to present the rewritten goal. Normalize only the
        // separate checked lookup key and the fresh-lowering fallback.
        let equality = if let Some(recorded) = lookup(view.surface_propositions, surface_equality) {
            recorded
        } else {
            let normalized = self.substitute_fixed_state_locals_in_proposition(surface_equality)?;
            let recorded = (matches!(self.context.as_ref(), ProofContext::FixedState(_))
                || self.focused_outcome_data().is_some())
            .then(|| lookup(&self.state().locals().checked_lowerings, &normalized))
            .flatten();
            match recorded {
                Some(equality) => equality,
                // The equality's direction is the order the tactic wrote it in.
                None => Box::new(
                    crate::kernel::KernelTerm::with_written_address_order(|| {
                        lower_fixed_state_proposition_with_assumptions(
                            &normalized,
                            self.facts().assumptions(),
                            view.parameter_binding,
                            view.fixed_state,
                            view.spec_definitions,
                        )
                    })
                    .map_err(|message| {
                        let source =
                            crate::surface::printing::source_click_proposition(surface_equality);
                        let source: String = source.chars().take(1024).collect();
                        self.step_error(format!(
                            "could not lower `rewrite` equality: {message}\n  equality: {source}"
                        ))
                    })?,
                ),
            }
        };
        let equality = Box::new(Proposition::clone(&equality));
        self.finish_rewrite(goal, equality, surface_equality, || {
            let (mut parameters, mut arguments) =
                crate::surface::diagnostics::local_naming_tables(view.fixed_state.state);
            parameters.extend(view.parameter_binding.parameters.iter().cloned());
            arguments.extend(view.parameter_binding.arguments.iter().cloned());
            (parameters, arguments)
        })
    }

    // Keep the by-value goal/equality pair in the rewrite worker rather than
    // every caller's frame; the expansion small-stack test pins this boundary.
    #[inline(never)]
    pub(super) fn finish_rewrite(
        &self,
        goal: Box<Proposition>,
        equality: Box<Proposition>,
        surface_equality: &SyntaxProposition,
        // Naming can scan unrelated locals. Construct these tables only
        // on refusal, preserving the selected fixed state's diagnostic names.
        naming_tables: impl FnOnce() -> (
            Vec<crate::languages::interface::ImportedParameter>,
            Vec<ProgramExpression>,
        ),
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if self.named_fact(surface_equality).is_some() {
            return Err(self.step_error("a rewrite requires explicit equality operands"));
        }
        // Name both sides: a rewrite that finds nothing to replace is
        // almost always an equality whose left side lowered to a different
        // term than the goal's (a load of another width, a value where the
        // goal has a load), which only the two lowered forms show.
        // An equality written over exact observations, `22208 ==
        // to_integer(n)`, is stated as its native comparison but rewrites the
        // Integer terms it was written over. Its sides are read as the
        // Integer operands of the same comparison written as an order, which
        // keeps each observation's signedness; that Integer equality is a
        // reading of the native fact, tried first, and the native form only
        // when it does not apply.
        let observed_reading = match surface_equality {
            SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } if crate::surface::proof::smart_closures::observes_exact_value(left)
                || crate::surface::proof::smart_closures::observes_exact_value(right) =>
            {
                let order = SyntaxProposition::Comparison {
                    left: left.clone(),
                    operator: ComparisonOperator::LessEqual,
                    right: right.clone(),
                };
                self.lower_integer_surface_proposition(&order, "`rewrite` equality")
                    .ok()
                    .map(|lowered| {
                        crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
                            &lowered,
                        )
                        .into_iter()
                        .next()
                        .unwrap_or(lowered)
                    })
                    .and_then(|reading| match reading.written_integer_comparison() {
                        Some((crate::kernel::IntegerComparisonOperator::LessEqual, [left, right], true)) => Some(Proposition::condition_is(crate::kernel::IntegerComparisonOperator::Equal.shared_condition(left, right), true)),
                        _ => None,
                    })
                    .and_then(|reading| {
                        self.facts()
                            .check_equality_rewrite(&goal, &reading)
                            .ok()
                            .filter(|rewritten| rewritten.proposition() != goal.as_ref())
                    })
            }
            _ => None,
        };
        let checked = match observed_reading {
            Some(rewritten) => Ok(rewritten),
            None => self.facts().check_equality_rewrite(&goal, &equality),
        };
        let mut rewritten = checked.map_err(|message| {
            let (parameters, arguments) = naming_tables();
            let mut reason = message;
            if let Some(mismatch) =
                crate::surface::diagnostics::describe_proposition_version_mismatch(
                    &goal,
                    &[equality.as_ref()],
                    "the equality was stated",
                    ParameterBinding::new(&parameters, &arguments),
                    &self.scope_names(),
                )
            {
                reason.push_str(&format!("\n  {mismatch}"));
                reason.push_str("\n  To rewrite across read versions, first state their equality and cite it with `rewrite`.");
            }
            // The structured diagnostic renders the requested equality and
            // current goal together, with the same names and label map as
            // premises and trace additions.
            self.step_error_with_requirement(
                reason,
                None,
                Some(("equality", equality.clone(), None)),
            )
        })?;
        let induction = self.uses_structural_induction();
        let checked_candidate =
            |rewritten: &mut crate::kernel::proof::equality_rewrite::CheckedEqualityRewrite,
             candidate: SyntaxProposition| {
                let lowered = self
                    .lower_surface_proposition_direct(&candidate, "rewritten Surface goal")
                    .ok()?;
                let accepted = if induction {
                    rewritten.try_present_induction_case_as(&lowered)
                } else {
                    rewritten.try_present_as(&lowered)
                };
                accepted.then_some(candidate)
            };
        // The rewritten goal is spelled from its kernel form; the carried
        // Surface goal is not edited (`docs/internals/raise-lower-principle.md`).
        // An explicit fact can already name the precise observation. Select
        // one source by the whole result, without enumerating equivalent
        // facts or trying alternate read identities; else raise the goal.
        let goal = rewritten.proposition();
        let recorded = self
            .local_surface_facts()
            .recorded_surface(goal)
            .or_else(|| self.context_surface_propositions()?.recorded_surface(goal))
            .cloned();
        let surface_goal = recorded
            .and_then(|candidate| checked_candidate(&mut rewritten, candidate))
            .or_else(|| {
                let candidate = self.structural_proposition_candidate(rewritten.proposition())?;
                checked_candidate(&mut rewritten, candidate)
            });
        let presentation = self.refinement_presentation(surface_goal, None);
        let (obligation, facts) =
            rewritten.into_obligation(presentation, self.refinement_outcome());
        let branch = OpenBranch::new(
            Obligation::Proposition(obligation),
            self.refined_branch_state(facts),
        );
        Ok(CheckedFocusedTransition::replacing(
            self.state().locals().clone(),
            Some(branch),
            Vec::new(),
            Vec::new(),
        ))
    }

    pub(super) fn apply_fact_from_scope(
        &self,
        fact: &SyntaxProposition,
    ) -> Result<KernelProofHandle, ClickError> {
        let fact = self.lower_cited_surface_proposition(fact, "`apply` fact")?;
        self.state
            .apply_fact_from_scope(&fact)
            .map_err(|message| self.step_error(message))
    }

    pub(super) fn apply_fact_using(
        &self,
        fact: &SyntaxProposition,
        premises: &[SyntaxProposition],
    ) -> Result<KernelProofHandle, ClickError> {
        let fact = self.lower_cited_surface_proposition(fact, "`apply` fact")?;
        let premises = premises
            .iter()
            .map(|premise| self.lower_cited_surface_proposition(premise, "`apply` premise"))
            .collect::<Result<Vec<_>, _>>()?;
        self.state
            .apply_fact(&fact, &premises)
            .map_err(|message| self.step_error(message))
    }

    /// The fixed-state data a result-aware checker consumes, resolved
    /// either from a fixed-state proof's borrowed context or from a focused branch
    /// function-outcome goal on an execution proof. This is the goal-aware
    /// fixed-state view: outcome goals own their result, post-state, surface
    /// lowerings, and effect facts, and borrow the frontier state for the
    /// remaining program-outcome proof data.
    pub(in crate::surface::proof) fn outcome_fixed_state_view(
        &self,
    ) -> Option<FixedStateOperationView<'_>> {
        self.outcome_fixed_state_view_with_effects(OutcomeEffectContext::Path)
    }

    /// Fixed-state data for a proposition scope opened on an execution
    /// frontier before a function outcome exists. The nested goal borrows the
    /// frontier state solely for lowering and requirement selection;
    /// checked fixed-state steps can refine only that proposition and proof-local
    /// bindings.
    pub(in crate::surface::proof) fn execution_fixed_state_view(
        &self,
    ) -> Option<FixedStateOperationView<'_>> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return None;
        };
        let execution = self.focused_branch()?.state.execution.as_deref()?;
        let fixed_state = FixedStateFrame::new(
            context.old_reference_state(&execution.core.frontier, &execution.core.state),
            &execution.core.state,
            None,
            &execution.presentation.recorded_states,
        );
        Some(FixedStateOperationView {
            claim_label: context.claim_label.printed(),
            tactic_index: context.tactic_index,
            effect_facts: &execution.core.effect_facts,
            parameter_binding: context.parameter_binding(),
            fixed_state: match frontier_returned_value(&execution.core.frontier) {
                Some(value) => fixed_state.with_retained_result(value),
                None => fixed_state,
            },
            surface_propositions: &execution.presentation.surface_propositions,
            spec_definitions: context.spec_definitions.without_termination(),
            theorem_environment: context.theorem_environment,
        })
    }

    pub(in crate::surface::proof) fn execution_proposition_fixed_state_view(
        &self,
    ) -> Option<FixedStateOperationView<'_>> {
        let Obligation::Proposition(goal) = self.focused_obligation()? else {
            return None;
        };
        if goal.outcome.is_some() {
            return None;
        }
        self.execution_fixed_state_view()
    }

    /// Fixed-state data for tactics on the execution frontier without a proposition goal.
    pub(in crate::surface::proof) fn execution_frontier_fixed_state_view(
        &self,
    ) -> Option<FixedStateOperationView<'_>> {
        matches!(self.focused_obligation(), Some(Obligation::Frontier(_)))
            .then(|| self.execution_fixed_state_view())
            .flatten()
    }

    /// The focused branch judgment's result-aware outcome proof data: a function-outcome
    /// goal owns its data, and a proposition judgment stated at an outcome
    /// borrows that outcome's data by identity.
    pub(in crate::surface::proof) fn focused_outcome_data(&self) -> Option<&Arc<OutcomeProofData>> {
        match self.focused_obligation()? {
            Obligation::FunctionOutcome(goal) => Some(&goal.data),
            Obligation::Proposition(goal) => goal.outcome.as_ref(),
            Obligation::Frontier(_) => None,
        }
    }

    /// Selects the edge of the checked call split `depth` nested `outcomes`
    /// inside the outermost one. The labels were derived from the exact
    /// source shape and checked outcome when the outcome goal was created,
    /// not from a user assertion.
    pub(in crate::surface::proof) fn checked_call_returned(
        &self,
        depth: usize,
    ) -> Result<bool, ClickError> {
        self.focused_outcome_data()
            .and_then(|data| data.call_routes.get(depth).copied())
            .ok_or_else(|| {
                self.step_error("`outcomes` requires a checked returned/threw call edge")
            })
    }

    pub(in crate::surface::proof) fn checked_return_open(
        &self,
        site: usize,
    ) -> Option<ReturnScopeEvidence> {
        self.focused_outcome_data()?
            .branch_decisions
            .opened_scopes
            .get(&site)
            .cloned()
    }

    pub(in crate::surface::proof) fn checked_return_join(
        &self,
        site: usize,
    ) -> Option<SurfacePathSelector> {
        self.focused_outcome_data()?
            .branch_decisions
            .checked_joins
            .get(&site)
            .cloned()
    }

    pub(in crate::surface::proof) fn private_join_coverage(
        &self,
        site: usize,
    ) -> Option<&crate::surface::proof::claim_proofs::ReturnCoverage> {
        let decisions = &self.focused_outcome_data()?.branch_decisions;
        decisions.rejoined_sites.get(&site)?;
        decisions.private_coverage.as_deref()
    }

    pub(in crate::surface::proof) fn resumes_return_join(&self) -> bool {
        let Some(execution) = self.execution() else {
            return false;
        };
        let Some(index) = execution
            .core
            .frontier
            .execution()
            .and_then(|paths| paths.paths().len().checked_sub(1))
        else {
            return false;
        };
        if index == 0
            && execution
                .presentation
                .partitioned_post_execution_tactics
                .is_empty()
        {
            return true;
        }
        let ev = execution.evidence_for_outcome(index);
        let presentation = &execution.presentation;
        presentation
            .post_execution_tactics
            .suffix_since(&presentation.partitioned_post_execution_tactics)
            .is_some_and(|pending| {
                pending.first().is_some_and(|first| {
                    ev.branch_decisions
                        .checked_joins
                        .get(&first.source_index)
                        .is_some()
                })
            })
    }

    pub(in crate::surface::proof) fn has_checked_sequence_step(&self, site: usize) -> bool {
        self.focused_outcome_data()
            .is_some_and(|data| data.branch_decisions.sequence_steps.contains_key(&site))
    }

    pub(in crate::surface::proof) fn checked_sequence_step(
        &self,
        site: usize,
    ) -> Option<(Self, ProofCertificate)> {
        let checked = self
            .focused_outcome_data()?
            .branch_decisions
            .sequence_steps
            .get(&site)?;
        Some((
            self.with_kernel_state(self.state.with_locals((*checked.locals).clone())),
            checked.certificate.clone(),
        ))
    }

    /// The arm the `match` deferred at `occurrence` took on the focused
    /// outcome path, and that arm's field bindings.
    pub(in crate::surface::proof) fn checked_outcome_match_arm(
        &self,
        occurrence: usize,
    ) -> Option<OutcomeMatchSelection> {
        self.focused_outcome_data()?
            .match_arms
            .get(&occurrence)
            .cloned()
    }

    /// Decides one explicit post-execution `if` from the focused branch outcome's
    /// exact fact context. The syntax driver may use the returned polarity to
    /// choose which source arm to visit, but it cannot manufacture a fact or
    /// successor: both alternatives are lowered and the kernel assumptions
    /// must establish exactly one of them on this `Proof` path.
    pub(in crate::surface::proof) fn checked_bound_guard(&self, occurrence: usize) -> Option<bool> {
        self.focused_outcome_data()?
            .branch_decisions
            .bound_guards
            .get(&occurrence)
            .copied()
    }

    pub(in crate::surface::proof) fn checked_outcome_if_value(
        &self,
        condition: &SyntaxProposition,
        execution_route: Option<usize>,
    ) -> Result<bool, ClickError> {
        if !matches!(
            self.focused_obligation(),
            Some(Obligation::FunctionOutcome(_))
        ) {
            return Err(self.step_error("post-execution `if` requires a focused outcome goal"));
        }
        let data = self
            .focused_outcome_data()
            .expect("a focused outcome judgment resolves its proof data");
        if let Some(position) = execution_route {
            return data.branch_decisions.value_for_route(position);
        }
        let mut recorded_value = None;
        for decision in data.branch_decisions.iter() {
            if &decision.condition != condition {
                continue;
            }
            if recorded_value.is_some_and(|value| value != decision.value) {
                return Err(self.step_error(
                    "focused outcome records both sides of the post-execution `if` condition",
                ));
            }
            recorded_value = Some(decision.value);
        }
        if let Some(value) = recorded_value {
            return Ok(value);
        }
        self.decide_outcome_if_from_facts(condition)
    }

    /// A guard that refers to an outcome-local obtain must be lowered in
    /// the current scope. An earlier decision with the same written names
    /// may refer to different bindings.
    pub(in crate::surface::proof) fn decide_outcome_if_from_facts(
        &self,
        condition: &SyntaxProposition,
    ) -> Result<bool, ClickError> {
        let negative_surface = SyntaxProposition::Not(Box::new(condition.clone()));
        let positive =
            self.lower_surface_proposition(condition, "post-execution `if` condition")?;
        let negative =
            self.lower_surface_proposition(&negative_surface, "post-execution `if` negation")?;
        let assumptions = self.facts().assumptions();
        let mut decided = crate::kernel::proof::fact_reasoning::branch_fact_lookup(assumptions);
        let positive_holds = self.facts().contains(&positive) || decided(&positive);
        let negative_holds = self.facts().contains(&negative)
            || decided(&negative)
            || fact_conflicts_with_assumptions(&positive, assumptions);
        match (positive_holds, negative_holds) {
            (true, false) => Ok(true),
            (false, true) => Ok(false),
            (false, false) => Err(self.step_error(format!(
                "focused outcome does not decide the post-execution `if` condition: `{}`",
                crate::surface::diagnostics::describe_click_proposition(condition)
            ))),
            (true, true) => Err(self.step_error(
                "focused outcome proves both sides of the post-execution `if` condition",
            )),
        }
    }

    /// Decides which arm of a `cases` after execution this focused outcome
    /// takes: `true` for the left side of `disjunction`. A recorded
    /// decision chooses the arm the path entered; otherwise a disjunct the
    /// outcome's facts establish does. Like `checked_outcome_if_value` this
    /// only selects source; the arm's tactics are checked on the path.
    pub(in crate::surface::proof) fn checked_outcome_cases_value(
        &self,
        disjunction: &SyntaxProposition,
        execution_route: Option<usize>,
    ) -> Result<bool, ClickError> {
        if !matches!(
            self.focused_obligation(),
            Some(Obligation::FunctionOutcome(_))
        ) {
            return Err(self.step_error("post-execution `cases` requires a focused outcome goal"));
        }
        let data = self
            .focused_outcome_data()
            .expect("a focused outcome judgment resolves its proof data");
        if let Some(position) = execution_route {
            return data.branch_decisions.value_for_route(position);
        }
        let (left, right) =
            crate::surface::split_case_disjunction(disjunction).ok_or_else(|| {
                self.step_error("a post-execution `cases` split is not on a disjunction")
            })?;
        for (surface, value) in [(&left, true), (&right, false)] {
            if data
                .branch_decisions
                .value_for_key(surface, ExecutionBranchDecisions::key(surface))?
                == Some(true)
            {
                return Ok(value);
            }
        }
        let assumptions = self.facts().assumptions();
        for (surface, value) in [(&left, true), (&right, false)] {
            let fact = self.lower_surface_proposition(surface, "post-execution `cases` case")?;
            if self.facts().contains(&fact)
                || crate::kernel::proof::fact_reasoning::holds_by_lookup_or_decision(
                    assumptions,
                    &fact,
                )
            {
                return Ok(value);
            }
        }
        Err(self.step_error(format!(
            "focused outcome does not decide which side of the `cases` disjunction holds: `{}`",
            crate::surface::diagnostics::describe_click_proposition(disjunction)
        )))
    }

    /// Resolves the view with the caller's effect-availability context: the
    /// transport checker consumes the path's own execution facts, while the
    /// theorem checker consumes the frontier-wide effect set.
    pub(in crate::surface::proof) fn outcome_fixed_state_view_with_effects(
        &self,
        effects: OutcomeEffectContext,
    ) -> Option<FixedStateOperationView<'_>> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return None;
        };
        let data = self.focused_outcome_data()?;
        let execution = self.focused_branch()?.state.execution.as_deref()?;
        let fixed_state = FixedStateFrame {
            at_exceptional_exit: data.core.is_exceptional,
            ..FixedStateFrame::from_result(
                context.old_reference_state(&execution.core.frontier, &execution.core.state),
                &data.core.state,
                (!data.core.is_exceptional)
                    .then_some(FixedStateResult::Retained(&data.core.result)),
                &data.recorded_states,
            )
        };
        Some(FixedStateOperationView {
            claim_label: context.claim_label.printed(),
            tactic_index: context.tactic_index,
            effect_facts: match effects {
                OutcomeEffectContext::Path => data.core.effect_facts.as_ref(),
                OutcomeEffectContext::Frontier => &execution.core.effect_facts,
            },
            parameter_binding: context.parameter_binding(),
            fixed_state,
            surface_propositions: &data.surface_propositions,
            spec_definitions: context.spec_definitions.without_termination(),
            theorem_environment: context.theorem_environment,
        })
    }

    /// The surface spellings recorded for this context's kernel facts.
    ///
    /// One place, so a diagnostic that wants to name a fact the way the proof
    /// wrote it reads the record premise selection already reads.
    pub(in crate::surface::proof) fn context_surface_propositions(
        &self,
    ) -> Option<&SurfacePropositionMap> {
        match self.context.as_ref() {
            ProofContext::Pure(context) => Some(&context.theorem_context.surface_requirements),
            ProofContext::FixedState(context) => Some(context.surface_propositions),
            ProofContext::Execution(_) => match self.focused_outcome_data() {
                Some(data) => Some(&data.surface_propositions),
                None => Some(&self.execution()?.presentation.surface_propositions),
            },
        }
    }

    /// Report the actual native checker result separately from source proof
    /// construction. Search-stage failures are retained by the solve driver;
    /// absence of a certificate is not evidence of a missing span premise.
    pub(in crate::surface::proof) fn unproved_loadable_range_goal_reason(&self) -> Option<String> {
        let written = self.written_goal()?;
        if !written.names_loadable_range() {
            return None;
        }
        let target = written.diagnostic_text();
        let accepted = match self.goal()? {
            Proposition::MemoryLoadable {
                memory,
                point,
                base,
                bytes,
                wide: true,
                ..
            } => self
                .facts()
                .assumptions()
                .proves_native_memory_loadable(memory, point, base, bytes),
            _ => {
                return Some(format!(
                    "no checked source proof was constructed for `{target}`"
                ));
            }
        };
        Some(if accepted {
            format!(
                "`{target}` is accepted by the kernel native view checker in the current proof context, but `close()` did not construct a checked source proof"
            )
        } else {
            format!(
                "the kernel native view checker did not establish `{target}` in the current proof context; `close()` did not construct a checked source proof"
            )
        })
    }
}

/// The value a completed execution returned, while its single return path
/// is still unfocused: a step that runs the body to its `return` leaves the
/// frontier at the function exit, and `result` names that path's value
/// there, as it does once the outcome is focused. Several paths, or a throw,
/// leave `result` unbound until a path is focused.
pub(in crate::surface::proof) fn frontier_returned_value(
    frontier: &ExecutionFrontier,
) -> Option<&crate::kernel::StoredExecutionValue> {
    let FrontierPosition::FunctionExit { execution } = &frontier.position else {
        return None;
    };
    if execution.path_count() != 1 {
        return None;
    }
    match execution.candidate_at(0)?.outcome() {
        FunctionOutcome::Return { value, .. } => Some(value),
        _ => None,
    }
}

#[cfg(test)]
mod outcome_case_tests {
    use super::*;

    #[test]
    fn repeated_execution_decisions_keep_exact_routes_with_logarithmic_lookup() {
        let condition = SyntaxProposition::PredicateCall {
            name: "repeated_guard".to_string(),
            arguments: Vec::new(),
        };
        for size in [8usize, 32, 128, 512] {
            let mut decisions = ExecutionBranchDecisions::default();
            for position in 0..size {
                decisions.push(ExecutionBranchDecision {
                    disjunction_arm: None,
                    fingerprint: std::sync::OnceLock::new(),
                    condition: condition.clone(),
                    value: position % 2 == 0,
                });
                decisions.record_route(position, position % 2 == 0);
            }
            let mut comparisons = 0;
            for position in 0..size {
                assert_eq!(
                    decisions.value_for_route(position).unwrap(),
                    position % 2 == 0
                );
                comparisons += decisions.by_route.lookup_comparisons(&position);
            }
            assert!(comparisons <= size * (2 * size.ilog2() as usize + 1));
            assert!(decisions.value_for_route(size).is_err());
            assert!(
                decisions.value(&condition).is_err(),
                "an unspecified occurrence stays ambiguous"
            );
        }
    }

    #[test]
    fn branch_decision_fingerprint_collisions_do_not_select_an_unrelated_case() {
        let selected = SyntaxProposition::PredicateCall {
            name: "selected".to_string(),
            arguments: Vec::new(),
        };
        let unrelated = SyntaxProposition::PredicateCall {
            name: "unrelated".to_string(),
            arguments: Vec::new(),
        };
        let mut decisions = ExecutionBranchDecisions::default();
        // Simulate a fingerprint collision: opposite values of a different
        // source condition must neither choose nor contradict this case.
        decisions.by_condition = decisions.by_condition.with_inserted(
            ExecutionBranchDecisions::key(&selected),
            vec![
                Arc::new(ExecutionBranchDecision {
                    disjunction_arm: None,
                    fingerprint: std::sync::OnceLock::new(),
                    condition: unrelated.clone(),
                    value: false,
                }),
                Arc::new(ExecutionBranchDecision {
                    disjunction_arm: None,
                    fingerprint: std::sync::OnceLock::new(),
                    condition: unrelated,
                    value: true,
                }),
                Arc::new(ExecutionBranchDecision {
                    disjunction_arm: None,
                    fingerprint: std::sync::OnceLock::new(),
                    condition: selected.clone(),
                    value: true,
                }),
            ],
        );
        assert_eq!(decisions.value(&selected).unwrap(), Some(true));
    }

    fn nested_splits(
        conditions: &[SyntaxProposition],
        positive: bool,
    ) -> Vec<DeferredPostExecutionTactic> {
        let mut steps = Vec::new();
        for (index, condition) in conditions.iter().enumerate().rev() {
            let (tail, empty) = (Arc::new(steps), Arc::new(Vec::new()));
            let (then_tactics, else_tactics) = if positive {
                (tail, empty)
            } else {
                (empty, tail)
            };
            steps = vec![DeferredPostExecutionTactic {
                lexical_bindings: None,
                reads_deferred_binding: false,
                tactic_index: index,
                source_index: index,
                tactic: PostExecutionTactic::If {
                    condition: condition.clone(),
                    disjunction: false,
                    execution_route: None,
                    ensuring: None,
                    then_tactics,
                    else_tactics,
                },
            }];
        }
        steps
    }

    #[test]
    fn nested_case_partition_work_visits_only_reached_nodes() {
        for size in [4, 8, 16, 32] {
            let conditions = (0..size)
                .map(|index| SyntaxProposition::PredicateCall {
                    name: format!("case_{index}"),
                    arguments: Vec::new(),
                })
                .collect::<Vec<_>>();
            let steps = nested_splits(&conditions, true);
            let visits = std::cell::Cell::new(0);
            let mut leaves = 0;
            let mut facts = Vec::new();
            let root = PureFactStore::default();
            partition_outcome_cases(
                &mut OutcomePartitioner {
                    join_root: None,
                    joining: false,
                    base: 0,
                    leaves: vec![],
                    coverage: Default::default(),
                    prepare: &|_, _, _, _, _| unreachable!(),
                    lower: &|condition, _, _| {
                        visits.set(visits.get() + 1);
                        let SyntaxProposition::PredicateCall { name, .. } = condition else {
                            unreachable!()
                        };
                        Ok(Proposition::Predicate {
                            name: name.clone(),
                            arguments: Vec::new(),
                        })
                    },
                    match_cases: &|_, _, _, _| unreachable!("the block has no match"),
                    prove: &|_, _, _, _, _| {
                        unreachable!("the block has no proposition obligations")
                    },
                    emit: &mut |_, _, _| leaves += 1,
                },
                outcome_cursor(&steps, None),
                &root,
                &root,
                &mut facts,
                OutcomeEvidence {
                    departure_tactics: None,
                    terminal_statement_case: None,
                    checked_leaf_facts: None,
                    loop_return: None,
                    call_routes: Vec::new(),
                    branch_decisions: ExecutionBranchDecisions::default(),
                    match_arms: PersistentMap::default(),
                    case_obligations: PersistentMap::default(),
                    checked_haves: PersistentMap::default(),
                    surface_propositions: SurfacePropositionMap::default(),
                    recorded_states: RecordedStates::default(),
                    generated_load_bindings: PersistentMap::default(),
                },
            )
            .unwrap();
            assert_eq!(visits.get(), size, "case-lowering work at size {size}");
            assert_eq!(
                leaves,
                size + 1,
                "no unrelated sibling combinations at size {size}"
            );
            assert!(facts.is_empty(), "each arm restores the shared fact cursor");
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../../scaling_tests/surface/proof/proof_object/fixed_state_steps/outcome_case_tests.rs"
        );
    }
}

/// The written endpoints of a `loadable(base[start..end])` surface segment.
#[path = "../driver/outcome_cases.rs"]
mod outcome_cases_driver;
