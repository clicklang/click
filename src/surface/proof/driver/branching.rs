//! A split retains evidence from every arm, including arms which left the
//! enclosing proof. Only continuing states are arguments to the join.
use crate::surface::ClickError;
use crate::surface::proof::proof_object::{ExecutionSplit, ReturnEdge};
use crate::surface::proof::{
    DeferredPostExecutionTactic, IndexedTactic, InternalProofNode, PersistentSequence,
    PostExecutionTactic, Proof, ProofTactic, ScopeCompletion,
};
use std::ops::ControlFlow;

/// Only departing paths need to walk all enclosing scopes. A survivor
/// crosses each boundary when the interpreter reaches its lexical end.
#[derive(Clone)]
pub(in crate::surface::proof) struct RestorationStack<B> {
    scopes: PersistentSequence<B>,
    depth: usize,
}

impl<B: Clone> RestorationStack<B> {
    pub(in crate::surface::proof) fn enter(parent: Option<&Self>, boundary: B) -> Self {
        let mut scopes = parent
            .map(|parent| parent.scopes.clone())
            .unwrap_or_default();
        scopes.push(boundary);
        Self {
            scopes,
            depth: parent.map_or(1, |parent| parent.depth + 1),
        }
    }

    /// An inner interface leaves only the scopes entered since that
    /// interface became active. Share the prefix without walking it.
    pub(in crate::surface::proof) fn innermost(&self, depth: usize) -> Self {
        debug_assert!(depth <= self.depth);
        Self {
            scopes: self.scopes.clone(),
            depth,
        }
    }

    pub(in crate::surface::proof) fn depart<S, X>(
        &self,
        state: S,
        restore: impl FnMut(S, &B) -> Result<S, X>,
    ) -> Result<S, X> {
        self.scopes
            .recent(self.depth)
            .into_iter()
            .try_fold(state, restore)
    }
}

/// The same lexical transition drives borrowed live continuations and
/// suspended return proofs. A finish retains this arm's remaining steps.
/// Crossing its boundary changes the parent to restoration only.
#[derive(Clone, Copy, PartialEq)]
enum Flow {
    Running,
    Finishing,
    Departing,
    Refuted,
}

enum Action<S, R> {
    Run(S),
    Restore(R),
}

impl Flow {
    fn next<S, R>(
        self,
        step: impl FnOnce() -> Option<S>,
        interface: impl FnOnce() -> Option<S>,
        restore: impl FnOnce() -> Option<R>,
    ) -> Option<Action<S, R>> {
        if matches!(self, Self::Running | Self::Finishing)
            && let Some(step) = step()
        {
            return Some(Action::Run(step));
        }
        if self == Self::Running
            && let Some(check) = interface()
        {
            return Some(Action::Run(check));
        }
        restore().map(Action::Restore)
    }
}

/// A function sequence can hand its final frontier back to the contract
/// driver. The root of a maintenance proof must complete one iteration.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EnclosingGoal {
    Function,
    Iteration,
    Proposition,
}

/// Only a bounded C arm needs to splice the parent's remaining statements
/// into the private path. The split also supplies context for loop steps
/// in call outcomes and in continuations that already crossed the boundary.
#[derive(Clone, Copy)]
pub(in crate::surface::proof) struct EnclosingArm<'r, 'a> {
    pub(in crate::surface::proof) record: &'r ExecutionSplit<'a>,
    owner: Option<crate::kernel::proof::BranchId>,
}

impl<'r, 'a> EnclosingArm<'r, 'a> {
    pub(in crate::surface::proof) fn bounded(
        record: &'r ExecutionSplit<'a>,
        take_then: bool,
    ) -> Self {
        Self {
            record,
            owner: Some(record.arm_id(take_then).expect("focused branch has an arm")),
        }
    }

    pub(in crate::surface::proof) fn context(record: &'r ExecutionSplit<'a>) -> Self {
        Self {
            record,
            owner: None,
        }
    }
}

/// Both a written finish and a C control transfer leave the bounded
/// region. The checker attaches the C suffix only on fallthrough.
pub(in crate::surface::proof) fn leave_bounded_arm<'a>(
    proof: Proof<'a>,
    owner: Option<EnclosingArm<'_, 'a>>,
) -> Result<Proof<'a>, ClickError> {
    match owner {
        Some(EnclosingArm {
            record,
            owner: Some(id),
            ..
        }) => proof.finish_bounded_arm(record, id),
        _ => Ok(proof),
    }
}

/// A live arm may inherit a bounded execution owner across logical splits.
/// Each child has its own finish permission. Transferring the owner once
/// lets the private suffix execute outside the original join.
pub(in crate::surface::proof) struct LiveArm<O, E> {
    goal: EnclosingGoal,
    owner: Option<O>,
    evidence: Option<E>,
    restore: bool,
    flow: Flow,
}

pub(in crate::surface::proof) enum LiveStep<O, E> {
    Run(Option<O>),
    Finish(Option<O>, E),
}

/// Give a lexical resource body and an ordinary proof the same C cursor.
/// A body is replaced only when a private step crosses a checked boundary.
pub(in crate::surface::proof) trait LiveState<'a>: Sized {
    fn proof(&self) -> &Proof<'a>;
    fn replace(self, proof: Proof<'a>) -> Self;
}

impl<'a> LiveState<'a> for Proof<'a> {
    fn proof(&self) -> &Self {
        self
    }

    fn replace(self, proof: Self) -> Self {
        proof
    }
}

impl<'r, 'a, E> LiveArm<EnclosingArm<'r, 'a>, E> {
    /// A written transfer consumes this arm's owner at this site. Neither
    /// the C checker nor an iteration leaf can inspect the remaining run.
    pub(in crate::surface::proof) fn interpret_steps<S, P: LiveState<'a>, X: From<ClickError>>(
        &mut self,
        state: S,
        proof: P,
        steps: &[IndexedTactic],
        mut check: impl FnMut(
            S,
            P,
            &IndexedTactic,
            LiveStep<EnclosingArm<'r, 'a>, E>,
        ) -> Result<ArmResult<S, P>, X>,
    ) -> Result<ArmResult<S, P>, X> {
        let mut steps = steps.iter();
        let checked = try_interpret_sequence(
            state,
            proof,
            |_| steps.next(),
            |state, proof, step| {
                // A loop can finish the last path inside a linear run.
                let current = proof.proof();
                current
                    .execution_continuation()
                    .check_indexed(current, step)?;
                let read = step.read_in(current.naming_state()).map_err(|error| {
                    current
                        .at_source_tactic(step.source_index)
                        .attach_step_diagnostic(error)
                })?;
                let step = read.as_ref();
                let event = if matches!(step.tactic, ProofTactic::Finish) {
                    let (owner, evidence) = self.finish().ok_or_else(|| {
                        proof
                            .proof()
                            .at_source_tactic(step.source_index)
                            .step_error("`finish()` requires a split arm")
                            .with_failed_tactic("finish")
                    })?;
                    LiveStep::Finish(owner, evidence)
                } else {
                    LiveStep::Run(self.owner)
                };
                check(state, proof, step, event)
            },
        )?;
        if checked.continuation.is_none() {
            let stopped = if checked.departures.refuted {
                ExecutionExit::Refutation
            } else {
                ExecutionExit::LoopGuard
            };
            let continuation = ExecutionContinuation::Finished(stopped);
            for step in steps {
                continuation.check_indexed(checked.evidence.proof(), step)?;
            }
            if self.goal == EnclosingGoal::Function {
                let next = checked
                    .evidence
                    .proof()
                    .clone()
                    .with_execution_continuation(continuation)?;
                return Ok(checked.map(|body| body.replace(next)));
            }
        }
        Ok(checked)
    }
}

impl<O: Copy, E> LiveArm<O, E> {
    pub(in crate::surface::proof) fn function(owner: Option<O>, evidence: Option<E>) -> Self {
        Self::new(EnclosingGoal::Function, owner, evidence)
    }

    pub(in crate::surface::proof) fn iteration(owner: Option<O>, evidence: Option<E>) -> Self {
        Self::new(EnclosingGoal::Iteration, owner, evidence)
    }

    fn new(goal: EnclosingGoal, owner: Option<O>, evidence: Option<E>) -> Self {
        Self {
            goal,
            owner,
            evidence,
            restore: false,
            flow: Flow::Running,
        }
    }

    pub(in crate::surface::proof) fn child(&self, evidence: E) -> Self {
        Self::new(self.goal, self.owner, Some(evidence))
    }

    /// A resource boundary has no goal of its own. The same permission
    /// to finish is in force on either side, and can be consumed only once.
    fn scope(&self) -> Self
    where
        E: Copy,
    {
        Self {
            restore: true,
            goal: self.goal,
            owner: self.owner,
            evidence: self.evidence,
            flow: self.flow,
        }
    }

    fn resume_scope(&mut self, scope: Self) {
        self.owner = scope.owner;
        self.evidence = scope.evidence;
        self.flow = scope.flow;
    }

    pub(in crate::surface::proof) fn in_scope<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T
    where
        E: Copy,
    {
        let mut scope = self.scope();
        let result = run(&mut scope);
        self.resume_scope(scope);
        result
    }

    /// At sequence end, a lexical scope must restore before control can
    /// leave. Only an unfinished arm can offer a live state to a join.
    /// An implicit transfer still needs the owner if a written finish
    /// has not already handed it to the checker.
    pub(in crate::surface::proof) fn end<S, T>(
        &mut self,
        state: S,
        transferred: bool,
        complete: impl FnOnce(S, Option<O>) -> T,
    ) -> ControlFlow<T, S> {
        let owes_goal = self.flow == Flow::Finishing
            || transferred
            || (self.goal == EnclosingGoal::Iteration && self.evidence.is_none());
        if self.restore || !owes_goal {
            ControlFlow::Continue(state)
        } else {
            ControlFlow::Break(complete(state, self.owner.take()))
        }
    }

    pub(in crate::surface::proof) fn owner(&self) -> Option<O> {
        self.owner
    }

    pub(in crate::surface::proof) fn finish(&mut self) -> Option<(Option<O>, E)> {
        let evidence = self.evidence.take()?;
        self.flow = Flow::Finishing;
        Some((self.owner.take(), evidence))
    }
}

pub(in crate::surface::proof) enum ScriptStep<E> {
    Run,
    Finish(E),
    AfterClose,
}

impl<E> LiveArm<(), E> {
    pub(in crate::surface::proof) fn proposition(target: E) -> Self {
        Self::new(EnclosingGoal::Proposition, None, Some(target))
    }
}

/// An interface can close before its enclosing arm. Keep the same source
/// iterator while switching to the private goal.
pub(in crate::surface::proof) fn interpret_script<T, E>(
    mut arm: Option<&mut LiveArm<(), E>>,
    steps: impl IntoIterator<Item = T>,
    is_finish: impl Fn(&T) -> bool,
    mut check: impl FnMut(T, ScriptStep<E>) -> Result<ArmResult<(), ()>, ClickError>,
) -> Result<(), ClickError> {
    let mut closed = false;
    interpret_sequence_with_evidence((), (), steps, |(), (), step| {
        let event = if is_finish(&step)
            && let Some((_, target)) = arm.as_deref_mut().and_then(LiveArm::finish)
        {
            closed = false;
            ScriptStep::Finish(target)
        } else if closed {
            ScriptStep::AfterClose
        } else {
            ScriptStep::Run
        };
        let running = matches!(event, ScriptStep::Run);
        let result = check(step, event)?;
        // A newly refuted sibling can remove the only continuation
        // of a private proof. Do not run its suffix on the finished arm.
        if result.continuation_eliminated() {
            return Ok(result);
        }
        if running
            && result.continuation.is_none()
            && (result.departures.finished || result.departures.refuted)
        {
            // A subsequent operation must be the transition or a diagnostic.
            closed = true;
            return Ok(ArmResult::continuing((), ()));
        }
        Ok(result)
    })?;
    Ok(())
}

/// A resumable sequence for drivers that must yield each operation to a
/// separate checker. The current arm owns its private suffix. On departure
/// each enclosing sequence drops its remaining operations and runs just
/// the restorations registered on entry.
pub(in crate::surface::proof) struct SequenceStack<'a, T, C, B, R = ()> {
    open_scopes: usize,
    // Only scopes already active at finish enclose the private suffix.
    unwinding: usize,
    frames: Vec<SequenceFrame<'a, T, C, B, R>>,
    arm: Option<usize>,
}

struct SequenceFrame<'a, T, C, B, R> {
    steps: SequenceSteps<'a, T>,
    enclosing_suffix: bool,
    context: C,
    // Inline exits also occur in the operation stream. The lexical tail
    // (an embedded scope close or final closer) runs only on unwinding.
    restores: Vec<(&'a T, Option<R>)>,
    tail: Option<(&'a T, Option<R>)>,
    boundary: Option<(B, Option<usize>)>,
    interface: Option<&'a T>,
    flow: Flow,
}

enum SequenceSteps<'a, T> {
    Root(std::vec::IntoIter<&'a T>),
    Block(&'a [T]),
}

pub(in crate::surface::proof) struct ScopeExit<R> {
    pub(in crate::surface::proof) evidence: R,
    pub(in crate::surface::proof) completion: ScopeCompletion,
}

pub(in crate::surface::proof) enum SequenceEvent<'a, T, C, B, R> {
    Step(&'a T, C),
    Interface(&'a T, C),
    Restore(&'a T, C, Option<ScopeExit<R>>),
    End(B, ScopeCompletion),
}

impl<'a, T, C: Clone, B, R> SequenceStack<'a, T, C, B, R> {
    pub(in crate::surface::proof) fn new(
        steps: impl Iterator<Item = &'a T>,
        context: C,
        inherited: impl Fn(&T) -> bool,
        tail: Option<&'a T>,
    ) -> Self {
        let steps: Vec<_> = steps.collect();
        let restores = steps
            .iter()
            .rev()
            .copied()
            .filter(|step| inherited(step))
            .map(|step| (step, None))
            .collect();
        Self {
            open_scopes: 0,
            unwinding: 0,
            frames: vec![SequenceFrame {
                steps: SequenceSteps::Root(steps.into_iter()),
                enclosing_suffix: false,
                context,
                restores,
                tail: tail.map(|step| (step, None)),
                boundary: None,
                interface: None,
                flow: Flow::Running,
            }],
            arm: None,
        }
    }

    pub(in crate::surface::proof) fn enter(
        &mut self,
        steps: &'a [T],
        context: C,
        boundary: Option<B>,
        interface: Option<&'a T>,
    ) {
        let boundary = boundary.map(|end| (end, self.arm.replace(self.frames.len())));
        self.frames.push(SequenceFrame {
            steps: SequenceSteps::Block(steps),
            enclosing_suffix: false,
            context,
            boundary,
            interface,
            restores: Vec::new(),
            tail: None,
            flow: Flow::Running,
        });
    }

    // A selected arm may first prove false during final checking.
    // At either depth it owes a continuation only for written siblings,
    // excluding registered inline restorations and the implicit closer.
    fn has_suffix(&self) -> bool {
        let frame = self.frames.last().expect("active sequence");
        let remaining = match &frame.steps {
            SequenceSteps::Root(rest) => rest.len(),
            SequenceSteps::Block(rest) => rest.len(),
        };
        frame.enclosing_suffix || remaining > frame.restores.len()
    }

    pub(in crate::surface::proof) fn destination(
        &self,
        site: usize,
        tactic: &'static str,
    ) -> ArmDestination {
        if self.has_suffix() {
            ArmDestination::Continuation(site, tactic)
        } else {
            ArmDestination::End
        }
    }

    pub(in crate::surface::proof) fn open(
        &mut self,
        body: Option<&'a [T]>,
        context: C,
        close: &'a T,
        evidence: R,
    ) {
        self.open_scopes += 1;
        let close = (close, Some(evidence));
        if let Some(body) = body {
            let enclosing_suffix = self.has_suffix();
            self.enter(body, context, None, None);
            let scope = self.frames.last_mut().expect("new scope");
            scope.enclosing_suffix = enclosing_suffix;
            scope.tail = Some(close);
        } else {
            self.frames
                .last_mut()
                .expect("active sequence")
                .restores
                .push(close);
        }
    }

    /// A checked contradiction in a selected arm retired the entire route.
    /// Only restorations and the contract tail remain in the root frame.
    pub(in crate::surface::proof) fn refuted_route(&self) -> bool {
        self.frames
            .first()
            .is_some_and(|frame| frame.flow == Flow::Refuted)
    }

    /// Dispatch the current joining arm's goal steps as the cursor reaches
    /// them. Yield the first operation belonging to the enclosing checker
    /// exactly once, including a finish or the interface check itself.
    pub(in crate::surface::proof) fn next_with_interface<X>(
        &mut self,
        mut check: impl FnMut(&B, &'a T) -> Result<bool, X>,
    ) -> Result<Option<SequenceEvent<'a, T, C, B, R>>, X> {
        while let Some(event) = self.next() {
            if let SequenceEvent::Step(step, _) = &event
                // A resource scope has its own cursor, but inherits
                // the nearest arm's proposition.
                && let Some(arm) = self.arm
                && self.frames[arm].flow == Flow::Running
                && let Some((boundary, _)) = self.frames[arm].boundary.as_ref()
                && check(boundary, step)?
            {
                continue;
            }
            return Ok(Some(event));
        }
        Ok(None)
    }

    pub(in crate::surface::proof) fn finish(&mut self) -> bool {
        let Some(arm) = self.arm else { return false };
        self.unwinding = self.open_scopes;
        self.frames[arm].flow = Flow::Finishing;
        true
    }

    pub(in crate::surface::proof) fn next(&mut self) -> Option<SequenceEvent<'a, T, C, B, R>> {
        loop {
            let frame = self.frames.last_mut()?;
            let action = frame.flow.next(
                || match &mut frame.steps {
                    SequenceSteps::Root(steps) => steps
                        .next()
                        .map(|step| SequenceEvent::Step(step, frame.context.clone())),
                    SequenceSteps::Block(steps) => steps.split_first().map(|(step, rest)| {
                        *steps = rest;
                        SequenceEvent::Step(step, frame.context.clone())
                    }),
                },
                || {
                    frame
                        .interface
                        .take()
                        .map(|check| SequenceEvent::Interface(check, frame.context.clone()))
                },
                || frame.restores.pop().or_else(|| frame.tail.take()),
            );
            match action {
                Some(Action::Run(event)) => return Some(event),
                Some(Action::Restore((step, evidence))) => {
                    let context = frame.context.clone();
                    return Some(SequenceEvent::Restore(step, context, self.exit(evidence)));
                }
                None => {}
            }
            let frame = self.frames.pop().expect("active sequence");
            let completion = match frame.flow {
                Flow::Running => ScopeCompletion::Rejoin,
                Flow::Finishing | Flow::Departing => ScopeCompletion::Private,
                Flow::Refuted => ScopeCompletion::Refuted,
            };
            self.propagate(completion);
            if let Some((end, parent)) = frame.boundary {
                self.arm = parent;
                return Some(SequenceEvent::End(end, completion));
            }
        }
    }

    // Both departures skip written siblings. Only a private proof
    // owns contract evidence beyond the end of its resource scopes.
    fn propagate(&mut self, completion: ScopeCompletion) {
        if let Some(parent) = self.frames.last_mut() {
            match completion {
                ScopeCompletion::Rejoin => {}
                ScopeCompletion::Private => parent.flow = Flow::Departing,
                ScopeCompletion::Refuted => parent.flow = Flow::Refuted,
            }
        }
    }

    /// A flat stream can explicitly reach a registered scope exit.
    pub(in crate::surface::proof) fn restored(&mut self) -> Option<ScopeExit<R>> {
        let (_, evidence) = self.frames.last_mut()?.restores.pop()?;
        self.exit(evidence)
    }

    fn exit(&mut self, evidence: Option<R>) -> Option<ScopeExit<R>> {
        let evidence = evidence?;
        let unwinding = self.open_scopes == self.unwinding;
        self.open_scopes -= 1;
        if unwinding {
            self.unwinding -= 1;
        }
        let completion = if self
            .frames
            .last()
            .is_some_and(|frame| frame.flow == Flow::Refuted)
        {
            ScopeCompletion::Refuted
        } else if unwinding {
            ScopeCompletion::Private
        } else {
            ScopeCompletion::Rejoin
        };
        Some(ScopeExit {
            evidence,
            completion,
        })
    }

    pub(in crate::surface::proof) fn has_open_scopes(&self) -> bool {
        self.open_scopes != 0
    }
}

/// A selected return arm is either a contract path retained by execution
/// or a logical join. Only the latter can owe a local interface.
pub(in crate::surface::proof) enum SelectedGoal {
    Contract,
    Join {
        site: usize,
        name: &'static str,
        interface: bool,
    },
}

pub(in crate::surface::proof) struct Selected<B> {
    boundary: B,
    destination: ArmDestination,
    joins_without_goal: bool,
}

/// The outcome adapter supplies bindings and evidence for a selected body.
/// It never receives the cursor of its enclosing block.
pub(in crate::surface::proof) enum Selection<'a, T, C, B, Y> {
    Checked(ScopeCompletion),
    Finish,
    Enter {
        body: &'a [T],
        context: C,
        boundary: Option<(SelectedGoal, B)>,
        interface: Option<&'a T>,
    },
    Yield(Y),
}

pub(in crate::surface::proof) trait SelectedOperations<'a, T: 'a, C, B, R> {
    type Goal;
    type Output;

    fn check_interface(
        &mut self,
        boundary: &B,
        goal: &mut Option<Self::Goal>,
        step: &'a T,
    ) -> Result<bool, ClickError>;
    fn resume(&mut self, goal: Self::Goal, joining: bool) -> Result<(), ClickError>;
    fn refuted(&self) -> bool;
    fn continuation_resolved(&self, site: usize) -> bool;
    fn end(&mut self, boundary: B, exit: ScopeCompletion) -> Result<(), ClickError>;
    fn inline_restoration(step: &T) -> bool;
    fn step(
        &mut self,
        step: &'a T,
        context: C,
        restoration: Option<ScopeExit<R>>,
        joins_without_goal: bool,
    ) -> Result<Selection<'a, T, C, B, Self::Output>, ClickError>;
}

impl<'a, T, C: Clone, B, R> SequenceStack<'a, T, C, Selected<B>, R> {
    /// Select one operation for the contract checker. Consume selection,
    /// private transfers, scope unwinding and boundary checks here, before
    /// yielding a leaf. Enclosing joins become active again by popping the
    /// arm frame, so an inner finish cannot change an outer arm's goal.
    pub(in crate::surface::proof) fn next_selected<D: SelectedOperations<'a, T, C, B, R>>(
        &mut self,
        domain: &mut D,
        continuations: &mut Continuations,
    ) -> Result<Option<D::Output>, ClickError> {
        let mut goal = None;
        while let Some(event) = self.next_with_interface(|selected, step| {
            domain.check_interface(&selected.boundary, &mut goal, step)
        })? {
            if let Some(active) = goal.take() {
                domain.resume(
                    active,
                    matches!(
                        event,
                        SequenceEvent::End(_, ScopeCompletion::Rejoin)
                            | SequenceEvent::Interface(..)
                    ),
                )?;
            }
            let (step, context, restore) = match event {
                SequenceEvent::Step(step, context) => {
                    let restore = if D::inline_restoration(step) {
                        self.restored()
                    } else {
                        None
                    };
                    (step, context, restore)
                }
                SequenceEvent::Interface(step, context) => (step, context, None),
                SequenceEvent::Restore(step, context, restore) => (step, context, restore),
                SequenceEvent::End(selected, completion) => {
                    let exit = match completion {
                        ScopeCompletion::Rejoin
                            if matches!(selected.destination, ArmDestination::Contract) =>
                        {
                            ScopeCompletion::Private
                        }
                        ScopeCompletion::Rejoin if domain.refuted() => {
                            self.propagate(ScopeCompletion::Refuted);
                            ScopeCompletion::Refuted
                        }
                        other => other,
                    };
                    if let ArmDestination::Continuation(site, _) = selected.destination
                        && exit != ScopeCompletion::Rejoin
                        && domain.continuation_resolved(site)
                    {
                        continuations.reached(site);
                    } else {
                        continuations.complete(selected.destination, exit);
                    }
                    domain.end(selected.boundary, exit)?;
                    continue;
                }
            };
            let joins_without_goal = self.arm.is_some_and(|index| {
                let frame = &self.frames[index];
                frame.flow == Flow::Running
                    && frame
                        .boundary
                        .as_ref()
                        .is_some_and(|(arm, _)| arm.joins_without_goal)
            });
            match domain.step(step, context, restore, joins_without_goal)? {
                Selection::Yield(operation) => return Ok(Some(operation)),
                Selection::Checked(exit) => self.propagate(exit),
                Selection::Finish => {
                    if !self.finish() {
                        return Err(ClickError::new(
                            "`finish()` requires a selected post-return proof arm",
                        ));
                    }
                }
                Selection::Enter {
                    body,
                    context,
                    boundary,
                    interface,
                } => {
                    let boundary = boundary.map(|(goal, boundary)| {
                        let (destination, joins_without_goal) = match goal {
                            SelectedGoal::Contract => (ArmDestination::Contract, false),
                            SelectedGoal::Join {
                                site,
                                name,
                                interface,
                            } => (self.destination(site, name), !interface),
                        };
                        Selected {
                            boundary,
                            destination,
                            joins_without_goal,
                        }
                    });
                    self.enter(body, context, boundary, interface);
                }
            }
        }
        Ok(None)
    }
}

pub(in crate::surface::proof) struct ArmResult<S, E> {
    pub(in crate::surface::proof) continuation: Option<S>,
    pub(in crate::surface::proof) evidence: E,
    pub(in crate::surface::proof) departures: Departures,
}

#[derive(Clone, Copy, Default)]
pub(in crate::surface::proof) struct Departures {
    pub(in crate::surface::proof) finished: bool,
    pub(in crate::surface::proof) refuted: bool,
}

impl std::ops::BitOrAssign for Departures {
    fn bitor_assign(&mut self, other: Self) {
        self.finished |= other.finished;
        self.refuted |= other.refuted;
    }
}

impl<S, E> ArmResult<S, E> {
    pub(in crate::surface::proof) fn continuing(state: S, evidence: E) -> Self {
        Self {
            continuation: Some(state),
            evidence,
            departures: Departures::default(),
        }
    }

    pub(in crate::surface::proof) fn after(mut self, earlier: Departures) -> Self {
        self.departures |= earlier;
        self
    }

    pub(in crate::surface::proof) fn finish(mut self) -> Self {
        self.departures.finished |= self.continuation.take().is_some();
        self
    }

    pub(in crate::surface::proof) fn refute(mut self) -> Self {
        self.departures.refuted |= self.continuation.take().is_some();
        self
    }

    /// The private exits were checked, and the only possible successors
    /// were excluded by facts. In contrast, a fork whose arms all chose
    /// to finish still diagnoses a written continuation.
    pub(in crate::surface::proof) fn continuation_eliminated(&self) -> bool {
        self.continuation.is_none() && self.departures.finished && self.departures.refuted
    }

    /// Selecting a single feasible arm is equivalent to checking that
    /// arm and refuting its sibling. A live selection still continues.
    pub(in crate::surface::proof) fn excluding_sibling(mut self) -> Self {
        if self.continuation.is_none() {
            self.departures.refuted = true;
        }
        self
    }

    /// A private path cannot report on its siblings. They may have
    /// reached the continuation, or been excluded by checked facts.
    pub(in crate::surface::proof) fn record_resolution(
        &self,
        site: usize,
        reached: &mut crate::persistent::PersistentSet<usize>,
    ) {
        if self.continuation_eliminated()
            || (self.continuation.is_some()
                && (self.departures.finished || self.departures.refuted))
        {
            *reached = reached.with_value(site);
        }
    }

    /// Transform only a live continuation. A terminal result still carries
    /// its evidence and the kinds of departure observed below it.
    pub(in crate::surface::proof) fn try_map_state<T>(
        self,
        f: impl FnOnce(S) -> Result<T, ClickError>,
    ) -> Result<ArmResult<T, E>, ClickError> {
        Ok(ArmResult {
            continuation: self.continuation.map(f).transpose()?,
            evidence: self.evidence,
            departures: self.departures,
        })
    }

    pub(in crate::surface::proof) fn map<T>(self, f: impl FnOnce(E) -> T) -> ArmResult<S, T> {
        ArmResult {
            continuation: self.continuation,
            evidence: f(self.evidence),
            departures: self.departures,
        }
    }
}

/// The caller supplies the checked partition and context-specific operations.
/// A nested split may contribute both a continuing state and private leaves.
pub(in crate::surface::proof) fn interpret_arms<A, S, E>(
    arms: impl IntoIterator<Item = A>,
    check: impl FnMut(A) -> Result<ArmResult<S, E>, ClickError>,
    mut join: impl FnMut(S, S) -> Result<S, ClickError>,
) -> Result<ArmResult<S, Vec<E>>, ClickError> {
    fold_arms(arms, check, |previous, state| match previous {
        Some(previous) => join(previous, state),
        None => Ok(state),
    })
}

/// A two-way execution fork retains both certificates on one cursor.
/// An infeasible edge contributes no departure. Only a checked departure
/// transfers the suffix to the other edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::surface::proof) enum PairRoute {
    Join,
    Resume(bool),
    Complete,
}

pub(in crate::surface::proof) enum Survivors<S> {
    One(S),
    Both(S, S),
}

/// Retain each live frontier until the owner can check its join interface.
/// Infeasible arms have neither a continuation nor a checked departure.
fn interpret_binary<A, S, X>(
    [first, second]: [A; 2],
    mut check: impl FnMut(bool, A) -> Result<Option<ArmResult<S, ()>>, X>,
) -> Result<ArmResult<Survivors<S>, ()>, X> {
    fold_arms(
        [(true, first), (false, second)],
        |(side, arm)| {
            Ok::<_, X>(check(side, arm)?.unwrap_or(ArmResult {
                continuation: None,
                evidence: (),
                departures: Departures::default(),
            }))
        },
        |previous, state| {
            Ok(match previous {
                None => Survivors::One(state),
                Some(Survivors::One(first)) => Survivors::Both(first, state),
                Some(Survivors::Both(..)) => unreachable!("binary split"),
            })
        },
    )
    .map(|result| result.map(|_| ()))
}

/// Each arm extends the checked cursor, even when it leaves the iteration.
/// Save the live frontiers separately so a departing second arm cannot
/// displace the first arm's continuation.
pub(in crate::surface::proof) fn interpret_siblings<A, S, E: Clone, X>(
    mut cursor: E,
    arms: [A; 2],
    mut check: impl FnMut(&E, usize, A) -> Result<Option<ArmResult<S, E>>, X>,
    resume: impl FnOnce(Survivors<(E, S)>) -> Result<(E, S), X>,
) -> Result<ArmResult<S, E>, X> {
    let result = interpret_binary(arms, |first, arm| {
        let Some(checked) = check(&cursor, usize::from(!first), arm)? else {
            return Ok::<_, X>(None);
        };
        cursor = checked.evidence;
        Ok(Some(ArmResult {
            continuation: checked.continuation.map(|at| (cursor.clone(), at)),
            evidence: (),
            departures: checked.departures,
        }))
    })?;
    let (evidence, continuation) = match result.continuation {
        Some(live) => {
            let (proof, at) = resume(live)?;
            (proof, Some(at))
        }
        None => (cursor, None),
    };
    Ok(ArmResult {
        evidence,
        continuation,
        departures: result.departures,
    })
}

pub(in crate::surface::proof) fn interpret_pair<A, X>(
    arms: [A; 2],
    mut check: impl FnMut(bool, A) -> Result<Option<ArmResult<(), ()>>, X>,
) -> Result<PairRoute, X> {
    let mut whole_arm_left = false;
    let result = interpret_binary(arms, |side, arm| {
        let Some(checked) = check(side, arm)? else {
            return Ok::<_, X>(None);
        };
        // A nested split can retain private exits and still rejoin.
        whole_arm_left |= checked.continuation.is_none();
        Ok(Some(ArmResult {
            continuation: checked.continuation.map(|()| side),
            evidence: (),
            departures: checked.departures,
        }))
    })?;
    Ok(match result.continuation {
        None => PairRoute::Complete,
        Some(Survivors::One(side)) if whole_arm_left => PairRoute::Resume(side),
        Some(_) => PairRoute::Join,
    })
}

/// A live execution split and a decoded, expanded split extend the same
/// lineage. Focus the next arm on the latest evidence, even when the
/// preceding arm has no continuation.
pub(in crate::surface::proof) fn interpret_execution_pair<'a, A, X>(
    mut cursor: Proof<'a>,
    arms: [A; 2],
    mut check: impl FnMut(&Proof<'a>, bool, A) -> Result<Option<Proof<'a>>, X>,
) -> Result<(Proof<'a>, PairRoute), X> {
    let route = interpret_pair(arms, |side, arm| {
        let Some(next) = check(&cursor, side, arm)? else {
            return Ok::<_, X>(None);
        };
        cursor = next;
        Ok(Some(execution_arm_result(&cursor)))
    })?;
    Ok((cursor, route))
}

/// A pair suspended across two child frames has exactly the same
/// continuation as the corresponding pair checked in place.
pub(in crate::surface::proof) fn checked_pair_route(
    first: &Proof<'_>,
    last: &Proof<'_>,
) -> PairRoute {
    let Ok(route) = interpret_pair(
        [execution_arm_result(first), execution_arm_result(last)],
        |_, result| Ok::<_, std::convert::Infallible>(Some(result)),
    );
    route
}

fn execution_arm_result(proof: &Proof<'_>) -> ArmResult<(), ()> {
    let checked = ArmResult::continuing((), ());
    if proof.execution_continuation() == ExecutionContinuation::Finished(ExecutionExit::Refutation)
    {
        checked.refute()
    } else if proof.is_at_function_exit() {
        checked.finish()
    } else {
        checked
    }
}

/// A wide split needs the whole surviving set for a balanced join. Only a
/// mixed split owns the shared suffix inside the split certificate.
pub(in crate::surface::proof) enum Partition<S> {
    Continue(Vec<S>),
    Complete(Vec<S>),
    Mixed { live: Vec<S>, finished: Vec<S> },
}

pub(in crate::surface::proof) fn interpret_partition<A, S, X>(
    arms: impl IntoIterator<Item = A>,
    mut check: impl FnMut(A) -> Result<Option<S>, X>,
    is_finished: impl Fn(&S) -> bool,
) -> Result<Partition<S>, X> {
    // An excluded arm has checked coverage but no outcome. A finished arm
    // contributes its outcome to the certificate and leaves the live join.
    let mut finished = Vec::new();
    let result = fold_arms(
        arms,
        |arm| {
            Ok::<_, X>(match check(arm)? {
                None => ArmResult {
                    continuation: None,
                    evidence: (),
                    departures: Departures {
                        refuted: true,
                        ..Departures::default()
                    },
                },
                Some(state) if is_finished(&state) => {
                    finished.push(state);
                    ArmResult {
                        continuation: None,
                        evidence: (),
                        departures: Departures {
                            finished: true,
                            ..Departures::default()
                        },
                    }
                }
                Some(state) => ArmResult::continuing(state, ()),
            })
        },
        |previous: Option<Vec<S>>, state| {
            let mut live = previous.unwrap_or_default();
            live.push(state);
            Ok(live)
        },
    )?;
    Ok(match result.continuation {
        None => Partition::Complete(finished),
        Some(live) if finished.is_empty() => Partition::Continue(live),
        Some(live) => Partition::Mixed { live, finished },
    })
}

fn fold_arms<A, S, T, E, X>(
    arms: impl IntoIterator<Item = A>,
    mut check: impl FnMut(A) -> Result<ArmResult<S, E>, X>,
    mut include: impl FnMut(Option<T>, S) -> Result<T, X>,
) -> Result<ArmResult<T, Vec<E>>, X> {
    let mut continuation = None;
    let mut evidence = Vec::new();
    let mut departures = Departures::default();
    for arm in arms {
        let checked = check(arm)?;
        evidence.push(checked.evidence);
        departures |= checked.departures;
        if let Some(state) = checked.continuation {
            continuation = Some(include(continuation, state)?);
        }
    }
    Ok(ArmResult {
        continuation,
        evidence,
        departures,
    })
}

/// Consume each operation once, including the one that ends the block.
/// A nested fork may have private exits and still supply a continuation.
/// Do not even request the next operation once the last path has left.
pub(in crate::surface::proof) fn try_interpret_sequence<S, T, E, X>(
    mut state: S,
    mut evidence: E,
    mut next: impl FnMut(&mut S) -> Option<T>,
    mut advance: impl FnMut(S, E, T) -> Result<ArmResult<S, E>, X>,
) -> Result<ArmResult<S, E>, X> {
    let mut departures = Departures::default();
    while let Some(step) = next(&mut state) {
        let checked = advance(state, evidence, step)?;
        let Some(next) = checked.continuation else {
            return Ok(checked.after(departures));
        };
        departures |= checked.departures;
        evidence = checked.evidence;
        state = next;
    }
    Ok(ArmResult {
        continuation: Some(state),
        departures,
        evidence,
    })
}

/// A false loop guard first checks facts at a fixed state. Its execution
/// cursor can only be materialized once the kernel has certified the exit.
/// Store the position reached by this cursor, never a copy of the suffix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::surface::proof) struct GuardTransfer {
    next: usize,
    finish: usize,
}

impl GuardTransfer {
    pub(in crate::surface::proof) fn resume(
        self,
        steps: &[ProofTactic],
    ) -> (&[ProofTactic], usize) {
        (&steps[self.next..], self.finish)
    }
}

pub(in crate::surface::proof) fn interpret_guard_sequence<P>(
    proof: P,
    steps: &[ProofTactic],
    mut source: usize,
    mut check: impl FnMut(P, usize, &ProofTactic) -> Result<P, ClickError>,
) -> Result<(P, Option<GuardTransfer>), ClickError> {
    let checked = interpret_sequence_with_evidence(
        (),
        (proof, None),
        steps.iter().enumerate(),
        |(), (proof, _), (index, step)| {
            if matches!(step, ProofTactic::Finish) {
                let transfer = GuardTransfer {
                    next: index + 1,
                    finish: source,
                };
                return Ok(ArmResult::continuing((), (proof, Some(transfer))).finish());
            }
            let proof = check(proof, source, step)?;
            source += crate::surface::proof::source_tactic_width(step);
            Ok(ArmResult::continuing((), (proof, None)))
        },
    )?;
    Ok(checked.evidence)
}

/// A partition visits the same lexical sequence as the operation checker.
/// Defer premises until a fork needs them. The checker owns trailing steps.
pub(in crate::surface::proof) enum PartitionStep {
    Skip,
    Defer,
    Bind,
    Finish,
    Fork { needs_prefix: bool },
}

/// At a fixed outcome, an arm can owe its own interface and have an
/// enclosing interface to finish. A wide `cases` has just one boundary.
#[derive(Clone, Copy, Default)]
pub(in crate::surface::proof) struct ReturnGoals {
    pub(in crate::surface::proof) current: Option<usize>,
    enclosing: Option<usize>,
}

impl ReturnGoals {
    pub(in crate::surface::proof) fn enter(self, step: &DeferredPostExecutionTactic) -> Self {
        if step.source_index >= crate::surface::proof::SYNTHETIC_CASES_SOURCE_INDEX_BASE {
            return self;
        }
        Self {
            current: match &step.tactic {
                PostExecutionTactic::If { ensuring, .. } => ensuring.is_some(),
                PostExecutionTactic::Match { source, .. } => source.ensuring.is_some(),
                _ => unreachable!("only logical splits introduce outcome interfaces"),
            }
            .then_some(step.source_index),
            enclosing: self.current.or(self.enclosing),
        }
    }

    /// Only leaving the last active interface creates a private
    /// contract path. Otherwise the enclosing join still owns this case.
    pub(in crate::surface::proof) fn finish_to_interface(&mut self) -> Option<usize> {
        self.current = None;
        self.enclosing
    }
}

/// Only an intervening fork needs the preceding fork's survivors joined
/// here. The final fork supplies its leaves directly to its enclosing arm.
/// A private arm loses its parent continuation at finish, but retains
/// ownership of its own sequence. Join any nested fork before leaving it.
pub(in crate::surface::proof) fn interpret_partition_sequence<'a, T, C: Clone, D, E>(
    cursor: SequenceStack<'a, T, C, ()>,
    domain: &mut D,
    scope_body: impl Fn(&'a T) -> Option<(&'a [T], &'a T)>,
    classify: impl Fn(&mut D, &'a T, &C, bool) -> Result<PartitionStep, ClickError>,
    mut join: impl FnMut(&mut D, E) -> Result<(), ClickError>,
    mut fork: impl FnMut(
        &mut D,
        &'a T,
        C,
        std::vec::Drain<'_, (C, &'a T)>,
    ) -> Result<ArmResult<(), E>, ClickError>,
) -> Result<ArmResult<(), Option<E>>, ClickError> {
    let mut prefix = Vec::new();
    let mut through_binding = 0;
    try_interpret_sequence(
        cursor,
        None,
        SequenceStack::next,
        |mut cursor, last, event| {
            let (step, scope) = match event {
                SequenceEvent::Step(step, scope) => (step, scope),
                SequenceEvent::End((), ScopeCompletion::Private) => {
                    if let Some(previous) = last {
                        join(domain, previous)?;
                    }
                    return Ok(ArmResult::continuing(cursor, None).finish());
                }
                SequenceEvent::End((), ScopeCompletion::Refuted) => {
                    return Ok(ArmResult::continuing(cursor, last).refute());
                }
                SequenceEvent::End((), ScopeCompletion::Rejoin) => {
                    return Ok(ArmResult::continuing(cursor, last));
                }
                SequenceEvent::Restore(step, scope, _) => (step, scope),
                SequenceEvent::Interface(..) => unreachable!("partitions have no interface"),
            };
            if let Some((body, close)) = scope_body(step) {
                cursor.open(Some(body), scope.clone(), close, ());
            }
            match classify(domain, step, &scope, !prefix.is_empty())? {
                PartitionStep::Skip => {}
                PartitionStep::Defer => prefix.push((scope, step)),
                PartitionStep::Bind => {
                    prefix.push((scope, step));
                    through_binding = prefix.len();
                }
                PartitionStep::Finish => {
                    cursor.finish();
                }
                PartitionStep::Fork { needs_prefix } => {
                    if let Some(previous) = last {
                        join(domain, previous)?;
                    }
                    let count = if needs_prefix {
                        prefix.len()
                    } else {
                        through_binding
                    };
                    through_binding = 0;
                    // Children receive only their written arm. The parent
                    // keeps its cursor even for a selected or synthetic edge.
                    let checked = fork(domain, step, scope, prefix.drain(..count))?;
                    return checked.map(Some).try_map_state(|()| Ok(cursor));
                }
            }
            Ok(ArmResult::continuing(cursor, last))
        },
    )?
    .try_map_state(|_| Ok(()))
}

/// Flatten lexical resource boundaries in source order, while preserving
/// the checked origin of a departure. The scheduler can always restore a
/// scope, even after every route to its next written operation has left.
pub(in crate::surface::proof) fn interpret_return_schedule<'a, X: From<ClickError>>(
    mut proof: Proof<'a>,
    step: &DeferredPostExecutionTactic,
    mut partition: impl FnMut(
        &Proof<'a>,
        &DeferredPostExecutionTactic,
        ExecutionExit,
    ) -> Result<ArmResult<(), Proof<'a>>, X>,
    mut record: impl FnMut(
        &Proof<'a>,
        &DeferredPostExecutionTactic,
        bool,
    ) -> Result<Proof<'a>, ClickError>,
) -> Result<Proof<'a>, X> {
    let mut cursor = SequenceStack::<_, _, ()>::new(std::iter::once(step), (), |_| false, None);
    while let Some(event) = cursor.next() {
        let step = match event {
            SequenceEvent::Step(step, ()) => step,
            SequenceEvent::Restore(close, (), _) => {
                proof.execution_continuation().check(
                    &proof,
                    close.source_index,
                    ScheduledStep::Restore,
                )?;
                proof = record(&proof, close, true)?;
                continue;
            }
            SequenceEvent::Interface(..) | SequenceEvent::End(..) => {
                unreachable!("no selected arm")
            }
        };
        if proof.execution_continuation() == ExecutionContinuation::Eliminated {
            continue;
        }
        // The enclosing sequence already admitted the outer node. Steps
        // decoded inside it are admitted here, before condition checking.
        if cursor.has_open_scopes() {
            let kind = match step.tactic {
                PostExecutionTactic::ImplicitSolve => ScheduledStep::ImplicitClose,
                _ => ScheduledStep::Written,
            };
            proof
                .execution_continuation()
                .check(&proof, step.source_index, kind)?;
        }
        if let Some((body, close)) = step.scope_body() {
            cursor.open(Some(body), (), close, ());
        }
        let Some(exit) = ExecutionExit::returned(&step.tactic) else {
            proof = record(&proof, step, false)?;
            continue;
        };
        let checked = partition(&proof, step, exit)?;
        proof = record(&checked.evidence, step, false)?;
        if checked.continuation_eliminated() {
            proof = proof.with_execution_continuation(ExecutionContinuation::Eliminated)?;
        } else if checked.continuation.is_none() {
            proof = proof.finish_execution_split(exit)?;
        }
    }
    Ok(proof)
}

/// An immutable route through a checked partition and the expansion
/// evidence produced along it. Consuming an edge never searches the route.
pub(in crate::surface::proof) struct ReturnPath<'a, E> {
    edges: &'a [ReturnEdge],
    continues: bool,
    settled: bool,
    pub(in crate::surface::proof) evidence: E,
}

impl<'a, E> ReturnPath<'a, E> {
    pub(in crate::surface::proof) fn new(
        continues: bool,
        edges: &'a [ReturnEdge],
        evidence: E,
    ) -> Self {
        Self {
            edges,
            continues,
            settled: false,
            evidence,
        }
    }

    pub(in crate::surface::proof) fn take_arm(
        &mut self,
        site: usize,
    ) -> Result<Option<(usize, bool)>, &'static str> {
        match self.edges.split_first() {
            Some((&ReturnEdge::Arm(at, arm), rest)) if at == site => {
                self.edges = rest;
                Ok(Some((arm, self.continues)))
            }
            _ if !self.continues || self.settled => Ok(None),
            _ => Err("missing outcome join edge"),
        }
    }

    pub(in crate::surface::proof) fn take_join(
        &mut self,
        site: usize,
    ) -> Result<bool, &'static str> {
        match self.edges.split_first() {
            Some((&ReturnEdge::Join(at), rest)) if at == site => {
                self.edges = rest;
                Ok(true)
            }
            Some((&ReturnEdge::Arm(at, _), _)) if at == site => {
                // The nested partition has consumed this whole path.
                // A completion of an enclosing interface still contributes
                // to its owner, but never enters the inner suffix.
                self.edges = &[];
                self.settled = true;
                Ok(self.continues)
            }
            None if !self.continues || self.settled => Ok(false),
            _ => Err("missing continuation of nested return split"),
        }
    }

    pub(in crate::surface::proof) fn complete(self) -> Result<Option<E>, &'static str> {
        if self.continues && !self.edges.is_empty() {
            return Err("unused outcome join edge");
        }
        // A settled path already contributed its certificate to the nested
        // join. Only its proof of the outer interface travels farther.
        Ok((self.continues && !self.settled).then_some(self.evidence))
    }
}

/// A private path hands its last suffix to the contract checker. Up to
/// that edge it can own nested joins, even after a written transfer.
pub(in crate::surface::proof) struct ReturnBlock<'p, 'r, 'a, E> {
    paths: &'p mut [&'r mut ReturnPath<'a, E>],
    joining: bool,
}

impl<'p, 'r, 'a, E> ReturnBlock<'p, 'r, 'a, E> {
    pub(in crate::surface::proof) fn new(paths: &'p mut [&'r mut ReturnPath<'a, E>]) -> Self {
        let joining = paths.iter().any(|path| path.continues);
        Self { paths, joining }
    }

    pub(in crate::surface::proof) fn joining(&self) -> bool {
        self.joining
    }

    pub(in crate::surface::proof) fn interpret<S, G>(
        self,
        root: &Proof<'_>,
        state: S,
        steps: &[DeferredPostExecutionTactic],
        check: impl FnMut(
            &mut S,
            &mut Option<G>,
            &DeferredPostExecutionTactic,
        ) -> Result<bool, ClickError>,
        mut advance: impl FnMut(
            S,
            Option<G>,
            Option<&DeferredPostExecutionTactic>,
            &mut [&mut ReturnPath<'a, E>],
        ) -> Result<ArmResult<S, ()>, ClickError>,
        refuted: impl FnOnce(&S) -> bool,
    ) -> Result<ArmResult<S, ()>, ClickError> {
        let Self { paths, joining } = self;
        if !joining && paths.iter().all(|path| path.edges.is_empty()) {
            return Ok(ArmResult::continuing(state, ()).finish());
        }
        let checked = interpret_block(
            state,
            steps,
            DeferredPostExecutionTactic::scope_body,
            check,
            |state, goal, step, has_suffix| {
                if !joining
                    && matches!(
                        step.map(|step| &step.tactic),
                        Some(PostExecutionTactic::Leaf(ProofTactic::Finish))
                    )
                {
                    return Ok(ArmResult::continuing(state, ()));
                }
                let result = advance(state, goal, step, paths)?;
                let split = step.and_then(|step| ExecutionExit::returned(&step.tactic));
                if let Some(step) = step
                    && has_suffix
                    && result.continuation.is_none()
                    && (joining || result.departures.refuted)
                    && !result.continuation_eliminated()
                {
                    ExecutionContinuation::Finished(split.unwrap_or(ExecutionExit::Refutation))
                        .check(root, step.source_index, ScheduledStep::Written)?;
                }
                // Only a split can consume a route edge. Linear steps and
                // restorations never need to inspect the list of paths.
                if split.is_some()
                    && paths
                        .iter()
                        .all(|path| (!path.continues || path.settled) && path.edges.is_empty())
                {
                    return Ok(result.finish());
                }
                Ok(result)
            },
        )?;
        Ok(if !joining {
            checked.finish()
        } else if checked.continuation.as_ref().is_some_and(refuted) {
            checked.refute()
        } else {
            checked
        })
    }
}

/// Drive a single arm with the same interface dispatch as a suspended
/// sequence. Hand the checked goal back at the next outcome operation or
/// at the join. A terminal child prevents even opening the next goal.
fn interpret_block<'a, T, S, G>(
    state: S,
    steps: &'a [T],
    scope_body: impl Fn(&'a T) -> Option<(&'a [T], &'a T)>,
    mut check: impl FnMut(&mut S, &mut Option<G>, &T) -> Result<bool, ClickError>,
    mut advance: impl FnMut(S, Option<G>, Option<&T>, bool) -> Result<ArmResult<S, ()>, ClickError>,
) -> Result<ArmResult<S, ()>, ClickError> {
    let mut stack = SequenceStack::<_, _, _>::new(std::iter::empty(), (), |_| false, None);
    stack.enter(steps, (), Some(()), None);
    try_interpret_sequence(
        state,
        (),
        |state| {
            let mut goal = None;
            stack
                .next_with_interface(|_, step| check(state, &mut goal, step))
                .transpose()
                .map(|event| {
                    if let Ok(SequenceEvent::Step(step, _)) = &event
                        && let Some((body, close)) = scope_body(step)
                    {
                        stack.open(Some(body), (), close, ());
                    }
                    (event, goal, stack.has_suffix())
                })
        },
        |state, (), (event, goal, has_suffix)| {
            let step = match event? {
                SequenceEvent::Step(step, _) => Some(step),
                SequenceEvent::End((), _) => None,
                SequenceEvent::Restore(step, _, _) => Some(step),
                SequenceEvent::Interface(..) => {
                    unreachable!("the block has no registered interface")
                }
            };
            advance(state, goal, step, has_suffix)
        },
    )
}

/// A fixed sequence takes the next operation from its source iterator.
pub(in crate::surface::proof) fn interpret_sequence_with_evidence<S, T, E>(
    state: S,
    evidence: E,
    steps: impl IntoIterator<Item = T>,
    advance: impl FnMut(S, E, T) -> Result<ArmResult<S, E>, ClickError>,
) -> Result<ArmResult<S, E>, ClickError> {
    let mut steps = steps.into_iter();
    try_interpret_sequence(state, evidence, |_| steps.next(), advance)
}

/// Independent step certificates accumulate in source order. Drivers that
/// extend one checked proof can thread it directly through the same loop.
pub(in crate::surface::proof) fn interpret_sequence<S, T, E>(
    state: S,
    steps: impl IntoIterator<Item = T>,
    mut advance: impl FnMut(S, T) -> Result<ArmResult<S, E>, ClickError>,
) -> Result<ArmResult<S, Vec<E>>, ClickError> {
    interpret_sequence_with_evidence(state, Vec::new(), steps, |state, mut evidence, step| {
        Ok(advance(state, step)?.map(|item| {
            evidence.push(item);
            evidence
        }))
    })
}

/// Between returned splits, a proven join (or a unique first input)
/// supplies one cursor. Until then coverage owns any unchecked prefix.
/// An empty shared prefix still carries the preceding join's bindings.
pub(in crate::surface::proof) struct ReturnSequence<'a> {
    pub(in crate::surface::proof) join_root: Option<usize>,
    pub(in crate::surface::proof) shared: Option<&'a [DeferredPostExecutionTactic]>,
    deferred: &'a [DeferredPostExecutionTactic],
}

impl<'a> ReturnSequence<'a> {
    pub(in crate::surface::proof) fn prepare<T>(
        pending: &'a [DeferredPostExecutionTactic],
        split: &DeferredPostExecutionTactic,
        first: bool,
        mut incoming: impl Iterator<Item = T>,
        checked: impl FnOnce(&T, usize) -> bool,
    ) -> Option<Self> {
        let sole = incoming.next().filter(|_| incoming.next().is_none());
        let join_root = (sole.is_some()
            && matches!(
                split.tactic,
                PostExecutionTactic::If {
                    execution_route: None,
                    ..
                } | PostExecutionTactic::Match { .. }
            ))
        .then_some(split.source_index);
        let shared = match (sole, pending.split_first()) {
            (Some(sole), Some((join, rest))) if checked(&sole, join.source_index) => Some(rest),
            _ if first && join_root.is_some() => Some(pending),
            _ if split.reads_deferred_binding => return None,
            _ => None,
        };
        Some(Self {
            join_root,
            shared: shared.filter(|_| !pending.is_empty()),
            deferred: if shared.is_none() { pending } else { &[] },
        })
    }

    pub(in crate::surface::proof) fn enter(
        &self,
        cursor: &mut SequenceStack<'a, DeferredPostExecutionTactic, Option<usize>, ()>,
    ) {
        if !self.deferred.is_empty() {
            cursor.enter(self.deferred, None, None, None);
        }
    }
}

/// Hand the remaining operations to the contract cursor as soon as an
/// enclosing obligation is reached. Certificates carry their own sites.
pub(in crate::surface::proof) fn interpret_return_prefix<S, E>(
    state: S,
    steps: &[DeferredPostExecutionTactic],
    mut advance: impl FnMut(S, &DeferredPostExecutionTactic) -> Result<(S, E), ClickError>,
) -> Result<(S, Vec<(usize, E)>), ClickError> {
    let prefix = steps
        .iter()
        .take_while(|step| !step.tactic.enters_contract_cursor());
    let result = interpret_sequence(state, prefix, |state, step| {
        let (next, evidence) = advance(state, step)?;
        Ok(ArmResult::continuing(next, (step.source_index, evidence)))
    })?;
    Ok((
        result.continuation.expect("prefix operations continue"),
        result.evidence,
    ))
}

/// Follow sibling links lazily. Arm bodies belong to the split that
/// checks them, and a departed path never asks for its next sibling.
pub(in crate::surface::proof) fn region_nodes(
    mut node: &InternalProofNode,
) -> impl Iterator<Item = &InternalProofNode> {
    std::iter::once(node).chain(std::iter::from_fn(move || {
        node = node.continuation()?.as_ref();
        Some(node)
    }))
}

/// The checked evidence of a split determines who owns the suffix. The
/// enclosing sequence alone is allowed to install a join or move its cursor.
/// Child arms run on their own frames without growing the Rust stack.
pub(in crate::surface::proof) enum CheckedSplit<'n, S, J> {
    Joined(S),
    Arms {
        state: S,
        join: J,
        body: &'n InternalProofNode,
        sibling: &'n InternalProofNode,
    },
}

impl<'n, S, J> CheckedSplit<'n, S, J> {
    /// Publish completed evidence or suspend the parent until the covered
    /// arms have checked. The resource adapter only knows how to attach
    /// the result to its parent.
    pub(in crate::surface::proof) fn attach<P, K, B, R>(
        self,
        parent: P,
        publish: impl FnOnce(P, S) -> Result<P, ClickError>,
        focus: impl FnOnce(S) -> P,
        retain: impl FnOnce(P, J) -> K,
    ) -> Result<ExecutionStep<'n, P, K, B, R>, ClickError> {
        Ok(match self {
            Self::Joined(state) => ExecutionStep::Applied(publish(parent, state)?),
            Self::Arms {
                state,
                join,
                body,
                sibling,
            } => ExecutionStep::Arms {
                state: focus(state),
                body,
                sibling,
                join: retain(parent, join),
            },
        })
    }
}

/// The context interprets one operation. A child receives its own cursor.
/// The interpreter alone keeps (and eventually advances) the parent's cursor.
pub(in crate::surface::proof) enum ExecutionStep<'n, S, J, B, R> {
    Applied(S),
    Stopped(S),
    /// The child borrows its enclosing arm's goal until restoration.
    Scope {
        state: S,
        body: &'n InternalProofNode,
        boundary: B,
        restore: R,
    },
    /// Each covered arm has a private sequence.
    Arms {
        state: S,
        body: &'n InternalProofNode,
        sibling: &'n InternalProofNode,
        join: J,
    },
}

/// A sequence owns its goal, position,
/// and the lexical scopes to restore on a private exit.
pub(in crate::surface::proof) struct LiveFrame<'r, 'a, T, F, B> {
    pub(in crate::surface::proof) cursor: LiveArm<EnclosingArm<'r, 'a>, T>,
    pub(in crate::surface::proof) function: Option<F>,
    pub(in crate::surface::proof) depth: usize,
    pub(in crate::surface::proof) scopes: Option<RestorationStack<B>>,
}

impl<T, F, B: Clone> LiveFrame<'_, '_, T, F, B> {
    fn arm(&self, evidence: T) -> Self {
        Self {
            cursor: self.cursor.child(evidence),
            function: None,
            depth: self.depth,
            scopes: self.scopes.clone(),
        }
    }
}

/// The suspended parent owns the other arm and its first result.
/// Neither child ever receives the enclosing sequence.
enum PendingChild<'n, S, J, R> {
    Scope(R),
    First(J, &'n InternalProofNode),
    Last(J, S),
}

/// End operations return to exactly the stored parent. A finishing arm can
/// itself have children. The number of *following* siblings is irrelevant
/// to that transfer, and a chain of final arms consumes no Rust call stack.
pub(in crate::surface::proof) fn interpret_execution_sequence<
    'n,
    'r,
    'a,
    S,
    T: Copy,
    F,
    J,
    B: Clone,
    R,
    D,
>(
    state: S,
    frame: LiveFrame<'r, 'a, T, F, B>,
    region: &'n InternalProofNode,
    arm_evidence: T,
    mut advance: impl FnMut(
        S,
        &'n InternalProofNode,
        &mut LiveFrame<'r, 'a, T, F, B>,
    ) -> Result<Result<ExecutionStep<'n, S, J, B, R>, D>, ClickError>,
    mut focus_sibling: impl FnMut(&S, &J) -> Result<S, ClickError>,
    mut complete: impl FnMut(S, S, J, &LiveFrame<'r, 'a, T, F, B>) -> Result<S, ClickError>,
    mut restore: impl FnMut(S, R, &LiveFrame<'r, 'a, T, F, B>) -> Result<S, ClickError>,
) -> Result<Result<S, D>, ClickError> {
    let result = try_interpret_sequence(
        (
            region_nodes(region),
            frame,
            Vec::<(_, LiveFrame<'r, 'a, T, F, B>, PendingChild<'n, S, J, R>)>::new(),
        ),
        state,
        |(nodes, _, _)| nodes.next(),
        |(mut nodes, mut frame, mut pending), state, node| {
            let checked = advance(state, node, &mut frame).map_err(Err)?.map_err(Ok)?;
            let state = match checked {
                ExecutionStep::Applied(state) => state,
                ExecutionStep::Stopped(state) => {
                    let Some((siblings, mut outer, child)) = pending.pop() else {
                        return Ok(ArmResult::continuing((nodes, frame, pending), state).finish());
                    };
                    nodes = siblings;
                    match child {
                        PendingChild::First(join, body) => {
                            let next = focus_sibling(&state, &join).map_err(Err)?;
                            frame = outer.arm(arm_evidence);
                            pending.push((nodes, outer, PendingChild::Last(join, state)));
                            nodes = region_nodes(body);
                            next
                        }
                        PendingChild::Last(join, first) => {
                            frame = outer;
                            complete(first, state, join, &frame).map_err(Err)?
                        }
                        PendingChild::Scope(boundary) => {
                            outer.cursor.resume_scope(frame.cursor);
                            frame = outer;
                            restore(state, boundary, &frame).map_err(Err)?
                        }
                    }
                }
                ExecutionStep::Scope {
                    state,
                    body,
                    boundary,
                    restore,
                } => {
                    let child = LiveFrame {
                        cursor: frame.cursor.scope(),
                        function: None,
                        depth: frame.depth + 1,
                        scopes: Some(RestorationStack::enter(frame.scopes.as_ref(), boundary)),
                    };
                    pending.push((nodes, frame, PendingChild::Scope(restore)));
                    nodes = region_nodes(body);
                    frame = child;
                    state
                }
                ExecutionStep::Arms {
                    state,
                    body,
                    sibling,
                    join,
                } => {
                    let child = frame.arm(arm_evidence);
                    pending.push((nodes, frame, PendingChild::First(join, sibling)));
                    nodes = region_nodes(body);
                    frame = child;
                    state
                }
            };
            Ok(ArmResult::continuing((nodes, frame, pending), state))
        },
    );
    match result {
        Ok(checked) => Ok(Ok(checked.evidence)),
        Err(Ok(reason)) => Ok(Err(reason)),
        Err(Err(error)) => Err(error),
    }
}

/// Once an iteration leaves a split, its remaining source operations
/// have no frontier. Returned arms retain their own deferred operations
/// up to the same lexical end as every other arm.
pub(in crate::surface::proof) fn interpret_iteration_sequence<'a, S>(
    state: S,
    proof: Proof<'a>,
    node: &InternalProofNode,
    mut advance: impl FnMut(
        S,
        Proof<'a>,
        &InternalProofNode,
    ) -> Result<ArmResult<S, Proof<'a>>, ClickError>,
) -> Result<ArmResult<S, Proof<'a>>, ClickError> {
    let mut nodes = region_nodes(node);
    let mut stopped = None;
    let checked =
        interpret_sequence_with_evidence(state, proof, &mut nodes, |state, proof, node| {
            proof.execution_continuation().check_node(&proof, node)?;
            let checked = advance(state, proof, node)?;
            if checked.continuation.is_none() && !checked.continuation_eliminated() {
                stopped = match node {
                    InternalProofNode::Linear { .. } if checked.departures.refuted => {
                        Some(ExecutionExit::Refutation)
                    }
                    InternalProofNode::Linear { .. } if checked.departures.finished => {
                        Some(ExecutionExit::LoopGuard)
                    }
                    _ => ExecutionExit::split(node),
                };
            }
            Ok(checked)
        })?;
    if let Some(exit) = stopped {
        for node in nodes {
            ExecutionContinuation::Finished(exit).check_node(&checked.evidence, node)?;
        }
    }
    Ok(checked)
}

/// The reason a written execution sequence has no successor. Names are
/// rendered only when reporting a rejected tactic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::surface::proof) enum ExecutionExit {
    If,
    Cases,
    Match,
    Branch,
    Outcomes,
    With,
    Refutation,
    LoopGuard,
}

impl ExecutionExit {
    fn split(node: &InternalProofNode) -> Option<Self> {
        use InternalProofNode::*;
        Some(match node {
            If { .. } => Self::If,
            Cases { .. } => Self::Cases,
            Branch { .. } | SwitchBranch { .. } => Self::Branch,
            Match { .. } => Self::Match,
            CallOutcomes { .. } => Self::Outcomes,
            Open { .. } => Self::With,
            Linear { .. } | Done => return None,
        })
    }

    fn returned(step: &PostExecutionTactic) -> Option<Self> {
        match step {
            PostExecutionTactic::If { disjunction, .. } => Some(Self::logical(*disjunction)),
            PostExecutionTactic::Match { .. } => Some(Self::Match),
            _ => None,
        }
    }

    pub(in crate::surface::proof) fn logical(cases: bool) -> Self {
        if cases { Self::Cases } else { Self::If }
    }

    pub(in crate::surface::proof) fn name(self) -> &'static str {
        match self {
            Self::If => "if",
            Self::Cases => "cases",
            Self::Match => "match",
            Self::Branch => "branch",
            Self::Outcomes => "outcomes",
            Self::With => "with",
            Self::Refutation => "close",
            Self::LoopGuard => "otherwise",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in crate::surface::proof) enum ExecutionContinuation {
    #[default]
    Ready,
    /// A fact has removed the last continuation. Only restorations remain.
    Eliminated,
    /// Each arm owns its contract suffix, including the scope restoration.
    PrivateArms(ExecutionExit),
    Finished(ExecutionExit),
}

#[derive(Clone, Copy)]
enum ScheduledStep {
    Written,
    Restore,
    ImplicitClose,
}

impl ExecutionContinuation {
    fn check_indexed(self, proof: &Proof<'_>, step: &IndexedTactic) -> Result<(), ClickError> {
        let kind = if matches!(step.tactic, ProofTactic::ImplicitSolve) {
            ScheduledStep::ImplicitClose
        } else {
            ScheduledStep::Written
        };
        self.check(proof, step.source_index, kind)
    }

    pub(in crate::surface::proof) fn check_node(
        self,
        proof: &Proof<'_>,
        node: &InternalProofNode,
    ) -> Result<(), ClickError> {
        if self == Self::Ready {
            return Ok(());
        }
        use InternalProofNode::*;
        match node {
            Done => Ok(()),
            Linear { tactics, .. } => tactics
                .iter()
                .try_for_each(|step| self.check_indexed(proof, step)),
            If { source_index, .. }
            | Cases { source_index, .. }
            | Branch { source_index, .. }
            | SwitchBranch { source_index, .. }
            | Match { source_index, .. }
            | CallOutcomes { source_index, .. }
            | Open { source_index, .. } => self.check(proof, *source_index, ScheduledStep::Written),
        }
    }

    fn check(
        self,
        proof: &Proof<'_>,
        source_index: usize,
        step: ScheduledStep,
    ) -> Result<(), ClickError> {
        let Some(exit) = self.blocked(step) else {
            return Ok(());
        };
        let proof = proof.clone().at_source_tactic(source_index);
        Err(match exit {
            ExecutionExit::Refutation => {
                proof.step_error("this tactic follows a `close()` that proved the path impossible")
            }
            ExecutionExit::LoopGuard => proof
                .step_error("the loop's finishing guard leaves no continuation for this tactic"),
            split => proof.no_split_continuation(split.name()),
        })
    }

    pub(in crate::surface::proof) fn after_split(exit: ExecutionExit, scoped: bool) -> Self {
        if scoped {
            Self::PrivateArms(exit)
        } else {
            Self::Finished(exit)
        }
    }

    /// Whether every arm of a split has left it, so nothing may follow.
    pub(in crate::surface::proof) fn follows_split(self) -> bool {
        match self {
            Self::Finished(exit) | Self::PrivateArms(exit) => {
                !matches!(exit, ExecutionExit::Refutation | ExecutionExit::LoopGuard)
            }
            Self::Ready | Self::Eliminated => false,
        }
    }

    fn blocked(self, step: ScheduledStep) -> Option<ExecutionExit> {
        match (self, step) {
            (Self::Ready | Self::Eliminated, _)
            | (_, ScheduledStep::Restore | ScheduledStep::ImplicitClose) => None,
            (Self::Finished(exit) | Self::PrivateArms(exit), ScheduledStep::Written) => Some(exit),
        }
    }
}

pub(in crate::surface::proof) enum ArmDestination {
    Contract,
    End,
    Continuation(usize, &'static str),
}

/// Each selected arm reports its outcome at its own boundary. A checked
/// join can also witness reachability on another path, in either order.
/// A split in an unselected arm has no entry and owes no continuation.
#[derive(Default)]
pub(in crate::surface::proof) struct Continuations(
    std::collections::BTreeMap<usize, Option<&'static str>>,
);

impl Continuations {
    fn reached(&mut self, site: usize) {
        self.0.insert(site, None);
    }

    pub(in crate::surface::proof) fn complete(
        &mut self,
        destination: ArmDestination,
        exit: ScopeCompletion,
    ) {
        if let ArmDestination::Continuation(site, tactic) = destination {
            if exit != ScopeCompletion::Rejoin {
                self.0.entry(site).or_insert(Some(tactic));
            } else {
                self.reached(site);
            }
        }
    }

    pub(in crate::surface::proof) fn unreached(self) -> Option<(usize, &'static str)> {
        self.0
            .into_iter()
            .find_map(|(site, missing)| missing.map(|tactic| (site, tactic)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn required_cleanup_never_reopens_a_finished_sequence() {
        use ExecutionExit::*;
        use ScheduledStep::*;
        for exit in [If, Cases, Match, With, Branch, Outcomes, LoopGuard] {
            for scoped in [false, true] {
                let ended = ExecutionContinuation::after_split(exit, scoped);
                assert_eq!(ended.blocked(Restore), None);
                assert_eq!(ended.blocked(ImplicitClose), None);
                assert_eq!(ended.blocked(Written), Some(exit));
            }
        }
    }

    #[test]
    fn continuation_requires_a_live_arm_at_the_same_occurrence() {
        let mut visits = Continuations::default();
        let split = |site| ArmDestination::Continuation(site, "cases");
        visits.complete(split(1), ScopeCompletion::Private);
        visits.complete(split(1), ScopeCompletion::Rejoin);
        visits.reached(2);
        visits.complete(split(2), ScopeCompletion::Refuted);
        visits.complete(split(3), ScopeCompletion::Refuted);
        visits.complete(split(3), ScopeCompletion::Private);
        assert_eq!(visits.unreached(), Some((3, "cases")));
    }

    #[test]
    fn lexical_scopes_inherit_the_suffix_but_nested_arms_own_theirs() {
        let mut stack = SequenceStack::<_, _, _>::new([].iter(), (), |_| false, None);
        stack.enter(&[1, 2], (), Some(()), None);
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(1, _))));
        stack.open(Some(&[3]), (), &4, ());
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(3, _))));
        assert!(stack.has_suffix());
        stack.enter(&[5], (), Some(()), None);
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(5, _))));
        assert!(!stack.has_suffix());
    }

    #[test]
    fn a_closed_interface_can_transfer_once_on_the_same_cursor() {
        let mut arm = LiveArm::proposition("outer");
        let mut visited = Vec::new();
        interpret_script(
            Some(&mut arm),
            0..3,
            |i| *i == 1,
            |i, event| {
                visited.push(i);
                let result = ArmResult::continuing((), ());
                match (i, event) {
                    (0, ScriptStep::Run) | (2, ScriptStep::Run) => Ok(result.finish()),
                    (1, ScriptStep::Finish("outer")) => Ok(result),
                    _ => panic!("unexpected transition at step {i}"),
                }
            },
        )
        .unwrap();
        assert_eq!(visited, [0, 1, 2]);
        assert!(arm.end((), false, |_, _| ()).is_break());
    }

    #[test]
    fn nested_live_arms_inherit_independent_finish_permissions() {
        let mut parent = LiveArm::iteration(Some(7), None::<()>);
        let mut left = parent.child(());
        let mut right = parent.child(());
        assert!(
            parent
                .child(())
                .end((), false, |_, _| unreachable!())
                .is_continue()
        );
        assert_eq!(
            parent.child(()).end((), true, |_, owner| owner),
            ControlFlow::Break(Some(7))
        );
        assert!(
            left.scope()
                .end((), true, |_, _| unreachable!())
                .is_continue()
        );
        left.in_scope(|outer| {
            outer.in_scope(|inner| {
                assert_eq!(inner.finish(), Some((Some(7), ())));
                assert!(inner.end((), true, |_, _| unreachable!()).is_continue());
            })
        });
        assert_eq!(
            left.end((), false, |_, owner| owner),
            ControlFlow::Break(None)
        );
        assert_eq!(left.owner(), None);
        assert_eq!(left.finish(), None);
        assert_eq!(right.finish(), Some((Some(7), ())));
        assert_eq!(parent.finish(), None);
        assert_eq!(parent.owner(), Some(7));
    }

    #[test]
    fn suspended_arms_keep_one_cursor_through_nested_scopes() {
        use crate::surface::proof::ProofContinuation;
        fn script(sites: &[usize]) -> InternalProofNode {
            sites
                .iter()
                .rev()
                .fold(InternalProofNode::Done, |rest, &site| {
                    InternalProofNode::Linear {
                        tactics: vec![IndexedTactic {
                            index: site,
                            source_index: site,
                            tactic: ProofTactic::Step,
                        }],
                        continuation: ProofContinuation::new(rest),
                    }
                })
        }
        // A suspended first arm finishes inside two scopes. The second
        // starts with its own finish permission before the shared sibling.
        for suffix in [false, true] {
            let root = script(if suffix { &[1, 8] } else { &[1] });
            let arm = script(&[2, 7]);
            let second = script(&[9]);
            let outer = script(&[3, 6]);
            let inner = script(&[4, 5]);
            let frame = LiveFrame {
                cursor: LiveArm::function(None, None),
                function: Some(()),
                depth: 0,
                scopes: None,
            };
            let events = interpret_execution_sequence(
                Vec::new(),
                frame,
                &root,
                (),
                |mut log, node, frame| {
                    let InternalProofNode::Linear { tactics, .. } = node else {
                        return Ok(Ok::<_, ()>(ExecutionStep::Stopped(log)));
                    };
                    let site = tactics[0].source_index;
                    log.push(site);
                    Ok(Ok(match site {
                        1 => ExecutionStep::Arms {
                            state: log,
                            sibling: &second,
                            join: 11,
                            body: &arm,
                        },
                        2 | 3 => ExecutionStep::Scope {
                            state: log,
                            body: if site == 2 { &outer } else { &inner },
                            boundary: site,
                            restore: 10 + site,
                        },
                        4 => ExecutionStep::Applied(log),
                        5 => {
                            assert_eq!(frame.depth, 2);
                            assert!(matches!(frame.cursor.finish(), Some((None, ()))));
                            ExecutionStep::Applied(log)
                        }
                        6 | 7 => {
                            assert!(frame.cursor.finish().is_none());
                            assert!(frame.cursor.owner().is_none());
                            ExecutionStep::Applied(log)
                        }
                        9 => {
                            assert!(matches!(frame.cursor.finish(), Some((None, ()))));
                            ExecutionStep::Applied(log)
                        }
                        8 => {
                            assert_eq!(frame.function, Some(()));
                            assert!(frame.cursor.finish().is_none());
                            ExecutionStep::Applied(log)
                        }
                        _ => unreachable!(),
                    }))
                },
                |_, join| {
                    assert_eq!(*join, 11);
                    Ok(Vec::new())
                },
                |mut first, mut second, join, _| {
                    first.append(&mut second);
                    first.push(join);
                    Ok(first)
                },
                |mut log, boundary, _| {
                    log.push(boundary);
                    Ok(log)
                },
            )
            .unwrap()
            .unwrap();
            let mut expected = vec![1, 2, 3, 4, 5, 13, 6, 12, 7, 9, 11];
            if suffix {
                expected.push(8);
            }
            assert_eq!(events, expected);
        }
    }

    #[test]
    fn guard_hands_off_at_the_written_transfer() {
        let guard = [
            ProofTactic::CloseByFact,
            ProofTactic::Finish,
            ProofTactic::Step,
        ];
        let (prefix, transfer) =
            interpret_guard_sequence(Vec::new(), &guard, 39, |mut visits, site, _| {
                visits.push(site);
                Ok(visits)
            })
            .unwrap();
        assert_eq!(prefix, [39]);
        let (suffix, site) = transfer.unwrap().resume(&guard);
        assert_eq!(site, 40);
        assert!(matches!(suffix, [ProofTactic::Step]));
    }

    #[test]
    fn a_return_route_takes_only_the_edges_its_partition_checked() {
        let edges = [
            ReturnEdge::Arm(7, 0),
            ReturnEdge::Join(11),
            ReturnEdge::Arm(16, 1),
        ];
        let mut live = ReturnPath::new(true, &edges, ());
        assert!(live.take_arm(16).is_err());
        assert_eq!(live.take_arm(7), Ok(Some((0, true))));
        assert_eq!(live.take_join(11), Ok(true));
        assert!(live.complete().is_err());
        let mut private = ReturnPath::new(false, &edges, ());
        assert_eq!(private.take_join(7), Ok(false));
        assert_eq!(private.take_arm(16), Ok(None));
        assert_eq!(private.complete(), Ok(None));
    }

    #[test]
    fn completion_belongs_to_the_enclosing_goal() {
        let mut function = LiveArm::function(None::<()>, None::<()>);
        let mut iteration = LiveArm::iteration(None::<()>, None::<()>);
        assert_eq!(
            function.end(1, false, |_, _| unreachable!()),
            ControlFlow::<(), _>::Continue(1)
        );
        assert_eq!(
            iteration.end(1, false, |state, _| state + 1),
            ControlFlow::Break(2)
        );
        for mut arm in [function.child(()), iteration.child(())] {
            arm.finish().unwrap();
            assert_eq!(
                arm.end(1, false, |state, _| state + 1),
                ControlFlow::Break(2)
            );
        }
    }

    #[test]
    fn private_suffix_runs_before_inner_and_outer_restorations() {
        let mut stack = SequenceStack::<_, _, _>::new([8, 9].iter(), (), |n| *n == 9, Some(&10));
        assert!(!stack.finish());
        stack.open(None, (), &7, ());
        stack.enter(&[6], (), Some("outer"), Some(&99));
        stack.open(None, (), &5, ());
        stack.enter(&[1, 2], (), Some("inner"), Some(&98));
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(1, _))));
        assert!(stack.finish());
        stack.open(None, (), &3, ());
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(2, _))));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::Restore(3, _, _))
        ));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::End("inner", ScopeCompletion::Private))
        ));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::Restore(5, _, _))
        ));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::End("outer", ScopeCompletion::Private))
        ));
        for expected in [7, 9, 10] {
            assert!(
                matches!(stack.next(), Some(SequenceEvent::Restore(n, _, _)) if *n == expected)
            );
        }
        assert!(stack.next().is_none());
    }

    #[test]
    fn finish_unwinds_only_scopes_active_at_transfer() {
        let mut stack = SequenceStack::new([].iter(), (), |_| false, None);
        stack.enter(&[], (), Some(()), None);
        stack.open(Some(&[]), (), &1, "outer");
        assert!(stack.finish());
        stack.open(None, (), &2, "private");
        let inner = stack.restored().unwrap();
        assert_eq!(inner.evidence, "private");
        assert_eq!(inner.completion, ScopeCompletion::Rejoin);
        assert!(stack.has_open_scopes());
        let Some(SequenceEvent::Restore(1, _, Some(outer))) = stack.next() else {
            panic!("missing outer restoration");
        };
        assert_eq!(outer.evidence, "outer");
        assert_eq!(outer.completion, ScopeCompletion::Private);
        assert!(!stack.has_open_scopes());
    }

    #[test]
    fn a_joining_goal_yields_to_outcome_steps_and_stops_at_a_private_exit() {
        let mut checked = Vec::new();
        let mut yielded = Vec::new();
        let result = interpret_block(
            (),
            &[1, 2, 3, 4, 5],
            |_| None,
            |_, active, &step| {
                checked.push(step);
                if step % 2 == 0 {
                    return Ok(false);
                }
                *active = Some(step);
                Ok(true)
            },
            |(), goal, step, _| {
                yielded.push((goal, step.copied()));
                let result = ArmResult::continuing((), ());
                Ok(if step == Some(&4) {
                    result.finish()
                } else {
                    result
                })
            },
        )
        .unwrap();
        assert_eq!(checked, [1, 2, 3, 4]);
        assert_eq!(yielded, [(Some(1), Some(2)), (Some(3), Some(4))]);
        assert!(result.departures.finished);
    }

    #[test]
    fn a_private_suffix_never_reenters_the_interface_checker() {
        let mut stack = SequenceStack::<_, _, _>::new([].iter(), (), |_| false, None);
        stack.enter(&[1, 2, 3], (), Some("arm"), Some(&4));
        let mut visited = Vec::new();
        let event = stack
            .next_with_interface(|_, step| {
                visited.push(*step);
                Ok::<_, ()>(*step == 1)
            })
            .unwrap();
        assert_eq!(visited, [1, 2]);
        assert!(matches!(event, Some(SequenceEvent::Step(2, _))));
        assert!(stack.finish());
        let event = stack
            .next_with_interface::<()>(|_, _| unreachable!())
            .unwrap();
        assert!(matches!(event, Some(SequenceEvent::Step(3, _))));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::End("arm", ScopeCompletion::Private))
        ));
    }

    #[test]
    fn continuing_sequence_checks_interface_and_resumes_once() {
        let mut stack = SequenceStack::<_, _, _>::new([4].iter(), (), |_| false, None);
        stack.enter(&[1], (), Some("arm"), Some(&2));
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(1, _))));
        assert!(matches!(stack.next(), Some(SequenceEvent::Interface(2, _))));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::End("arm", ScopeCompletion::Rejoin))
        ));
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(4, _))));
        assert!(stack.next().is_none());
    }

    #[test]
    fn an_inline_scope_exit_is_not_a_shared_suffix() {
        let mut stack = SequenceStack::<_, _, _>::new([].iter(), (), |_| false, None);
        stack.enter(&[1, 2], (), Some("outer"), None);
        stack.open(None, (), &2, ());
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(1, _))));
        assert!(!stack.has_suffix());
        stack.enter(&[3], (), Some("inner"), None);
        assert!(stack.finish());
        assert!(matches!(stack.next(), Some(SequenceEvent::Step(3, _))));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::End("inner", ScopeCompletion::Private))
        ));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::Restore(2, _, _))
        ));
        assert!(matches!(
            stack.next(),
            Some(SequenceEvent::End("outer", ScopeCompletion::Private))
        ));
        assert!(stack.next().is_none());
    }

    #[test]
    fn private_departures_restore_inner_scopes_first() {
        let outer = RestorationStack::enter(None, 5);
        let middle = RestorationStack::enter(Some(&outer), 3);
        let inner = RestorationStack::enter(Some(&middle), 1);
        let mut seen = Vec::new();
        let result = inner.depart((), |(), scope| {
            seen.push(*scope);
            if *scope == 3 { Err(()) } else { Ok(()) }
        });
        assert_eq!(result, Err(()));
        assert_eq!(seen, [1, 3]);
        let local = RestorationStack::enter(Some(&inner.innermost(1)), 0);
        assert_eq!(
            local.depart(vec![], |mut steps, scope| {
                steps.push(*scope);
                Ok::<_, ()>(steps)
            }),
            Ok(vec![0, 1])
        );
        assert_eq!(
            inner.depart(vec![], |mut steps, scope| {
                steps.push(*scope);
                Ok::<_, ()>(steps)
            }),
            Ok(vec![1, 3, 5])
        );
    }

    #[test]
    fn pair_transfers_the_suffix_only_when_a_whole_arm_leaves() {
        let route = |arms| interpret_pair(arms, |_, arm| Ok::<_, ()>(arm)).unwrap();
        let live = || Some(ArmResult::continuing((), ()));
        let finished = || Some(ArmResult::continuing((), ()).finish());
        let refuted = || Some(ArmResult::continuing((), ()).refute());
        let partial = || {
            let mut arm = ArmResult::continuing((), ());
            arm.departures.finished = true;
            Some(arm)
        };
        assert_eq!(route([live(), live()]), PairRoute::Join);
        assert_eq!(route([partial(), live()]), PairRoute::Join);
        assert_eq!(route([None, partial()]), PairRoute::Join);
        assert_eq!(route([live(), None]), PairRoute::Join);
        assert_eq!(route([finished(), live()]), PairRoute::Resume(false));
        assert_eq!(route([partial(), refuted()]), PairRoute::Resume(true));
        assert_eq!(route([finished(), refuted()]), PairRoute::Complete);
        assert_eq!(route([None, refuted()]), PairRoute::Complete);
    }

    #[test]
    fn wide_partition_excludes_impossible_arms_and_preserves_each_groups_order() {
        let mut visited = Vec::new();
        let result = interpret_partition(
            [5, 2, 3, 4, 1, 0],
            |arm| {
                visited.push(arm);
                Ok::<_, ()>((arm != 3).then_some(arm))
            },
            |arm| arm % 2 == 1,
        )
        .unwrap();
        assert_eq!(visited, [5, 2, 3, 4, 1, 0]);
        let Partition::Mixed { live, finished } = result else {
            panic!("expected both exits and survivors");
        };
        assert_eq!(live, [2, 4, 0]);
        assert_eq!(finished, [5, 1]);
    }

    #[test]
    fn partitions_join_once_and_keep_earlier_departures() {
        let mut stack = SequenceStack::<_, _, _>::new(std::iter::empty(), (), |_| false, None);
        stack.enter(&[0, 1, 2, 3, 4], (), Some(()), None);
        let mut joins = Vec::new();
        let result = interpret_partition_sequence(
            stack,
            &mut joins,
            |_| None,
            |_, &step, _, _| {
                Ok(match step {
                    0 => PartitionStep::Defer,
                    1..=3 => PartitionStep::Fork {
                        needs_prefix: step == 2,
                    },
                    _ => panic!("read after the last path left"),
                })
            },
            |joins, fork| {
                joins.push(fork);
                Ok(())
            },
            |_, &step, (), prefix| {
                assert_eq!(prefix.len(), usize::from(step == 2));
                let mut checked = ArmResult::continuing((), step);
                checked.departures.finished = step == 1;
                Ok(if step == 3 { checked.refute() } else { checked })
            },
        )
        .unwrap();
        assert_eq!(joins, [1, 2]);
        assert_eq!(result.evidence, Some(3));
        assert!(result.continuation.is_none());
        assert!(result.departures.finished && result.departures.refuted);
    }

    #[test]
    fn partition_finish_keeps_its_private_suffix_outside_the_fork() {
        let mut stack = SequenceStack::<_, _, _>::new([4].iter(), (), |_| false, None);
        stack.enter(&[0, 1, 2, 3], (), Some(()), None);
        let result = interpret_partition_sequence(
            stack,
            &mut (),
            |_| None,
            |_, &step, _, _| {
                Ok(match step {
                    0 => PartitionStep::Finish,
                    1 => PartitionStep::Defer,
                    2 => PartitionStep::Fork {
                        needs_prefix: false,
                    },
                    3 => PartitionStep::Skip,
                    _ => panic!("parent suffix visited"),
                })
            },
            |_, previous| {
                assert_eq!(previous, 2);
                Ok(())
            },
            |_, &step, (), prefix| {
                assert_eq!(prefix.len(), 0);
                Ok(ArmResult::continuing((), step))
            },
        )
        .unwrap();
        assert_eq!(result.evidence, None);
        assert!(result.continuation.is_none() && result.departures.finished);
    }

    #[test]
    fn sequence_transfer_replaces_the_old_suffix_and_preserves_declines() {
        let mut visited = Vec::new();
        let result = try_interpret_sequence(0..3, (), Iterator::next, |mut steps, (), step| {
            visited.push(step);
            match step {
                1 => steps = 3..6,
                4 => return Err("declined"),
                _ => {}
            }
            Ok(ArmResult::continuing(steps, ()))
        });
        assert!(matches!(result, Err("declined")));
        assert_eq!(visited, [0, 1, 3, 4]);
    }

    #[test]
    fn sequence_threads_one_cursor_across_private_exits() {
        struct Cursor(usize);
        let result = interpret_sequence_with_evidence(
            (),
            Cursor(0),
            0..10_000,
            |(), Cursor(position), step| {
                assert_eq!(position, step);
                let mut checked = ArmResult::continuing((), Cursor(position + 1));
                if step == 0 {
                    checked.departures.finished = true;
                }
                Ok(if step == 9_999 {
                    checked.refute()
                } else {
                    checked
                })
            },
        )
        .unwrap();
        assert!(result.continuation.is_none());
        assert!(result.departures.finished && result.departures.refuted);
        assert_eq!(result.evidence.0, 10_000);
    }

    #[test]
    fn sequence_stops_at_last_departure_and_retains_the_terminator() {
        for finish in [true, false] {
            let steps = [1, 2]
                .into_iter()
                .chain(std::iter::once_with(|| panic!("read past termination")));
            let result = interpret_sequence(0, steps, |state, step| {
                let next = ArmResult::continuing(state + step, step);
                Ok(if step == 1 {
                    next
                } else if finish {
                    next.finish()
                } else {
                    next.refute()
                })
            })
            .unwrap();
            assert_eq!(result.continuation, None);
            assert_eq!(result.departures.finished, finish);
            assert_eq!(result.departures.refuted, !finish);
            assert_eq!(result.evidence, [1, 2]);
        }
    }

    #[test]
    fn sequence_continues_after_partial_departure_then_stops_at_exhausted_fork() {
        let result = interpret_sequence(0, [1, 2, 3], |state, step| {
            assert_eq!(state, step - 1);
            assert_ne!(step, 3);
            interpret_arms(
                [true, false],
                |private| {
                    let arm = ArmResult::continuing(state + 1, private);
                    Ok(if private {
                        arm.finish()
                    } else if step == 2 {
                        arm.refute()
                    } else {
                        arm
                    })
                },
                |_, _| panic!("at most one survivor"),
            )
        })
        .unwrap();
        assert!(result.continuation.is_none());
        assert!(result.departures.finished && result.departures.refuted);
        assert_eq!(result.evidence, [vec![true, false], vec![true, false]]);
    }

    #[test]
    fn nested_departures_keep_evidence_and_only_join_live_states() {
        let nested = interpret_arms(
            [0, 1, 2],
            |n| {
                let arm = ArmResult::continuing(n, n);
                Ok(match n {
                    0 => arm.finish(),
                    1 => arm.refute(),
                    _ => arm,
                })
            },
            |_, _| panic!("only one arm continues"),
        )
        .unwrap();
        let joined = interpret_arms([nested, ArmResult::continuing(3, vec![3])], Ok, |a, b| {
            Ok(a + b)
        })
        .unwrap();
        assert_eq!(joined.continuation, Some(5));
        assert!(joined.departures.finished && joined.departures.refuted);
        assert_eq!(joined.evidence, [vec![0, 1, 2], vec![3]]);
    }

    #[test]
    fn exhausted_split_keeps_both_certificates() {
        let result = interpret_arms(
            [true, false],
            |live| {
                let arm = ArmResult::continuing((), live);
                Ok(if live { arm.finish() } else { arm.refute() })
            },
            |_, _| panic!("no states to join"),
        )
        .unwrap();
        assert!(result.continuation.is_none());
        assert_eq!(result.evidence, [true, false]);
    }
}
