//! Source proof orchestration.
use super::*;
use crate::surface::proof::driver::ProofDriver;
use crate::surface::proof::driver::branching::{
    ArmResult, PairRoute, interpret_execution_pair, interpret_sequence_with_evidence,
};

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Replay the decoded steps of a C branch. Only an advancing operation
    /// crosses a checked C boundary. Logical steps keep their current state.
    fn apply_execution_steps_within(
        &self,
        enclosing: &[&ExecutionSplit<'a>],
        steps: &[ProofStep],
    ) -> Result<Proof<'a>, ClickError> {
        let checked = interpret_sequence_with_evidence(
            enclosing,
            self.proof.clone(),
            steps,
            |mut enclosing, mut proof, step| {
                if matches!(step, ProofStep::Step | ProofStep::If { .. }) {
                    while proof.is_at_region_boundary() {
                        let Some((record, parent)) = enclosing.split_last() else {
                            break;
                        };
                        proof = proof.continue_arm_into_parent_frontier(record)?;
                        enclosing = parent;
                    }
                }
                let next = match step {
                    ProofStep::If {
                        condition,
                        then_proof,
                        else_proof,
                        ..
                    } => proof.driver().apply_execution_if_within(
                        enclosing,
                        condition,
                        then_proof.steps(),
                        else_proof.steps(),
                    )?,
                    _ => proof.driver().apply_step(step.clone())?,
                };
                Ok(ArmResult::continuing(enclosing, next))
            },
        )?;
        Ok(checked.evidence)
    }

    /// Applies one expanded arm of the split `arm_enclosing` ends with,
    /// inside the bounded arms before it.
    fn apply_focused_expanded_execution_arm(
        &self,
        arm_enclosing: &[&ExecutionSplit<'a>],
        take_then: bool,
        surface_condition: &SyntaxProposition,
        steps: &[ProofStep],
    ) -> Result<Proof<'a>, ClickError> {
        let proof_object = self.proof;
        let record = arm_enclosing
            .last()
            .expect("an expanded arm runs inside its own split");
        let Some((proof, entry_steps)) = proof_object.focus_expanded_execution_arm_entry(
            record,
            take_then,
            surface_condition,
            steps,
        )?
        else {
            return Err(self
                .proof
                .step_error("cannot advance an infeasible expanded execution arm"));
        };
        proof
            .driver()
            .apply_execution_steps_within(arm_enclosing, &steps[entry_steps..])
    }

    /// The C frontier distinguishes a decoded branch from a logical split
    /// inside the arm. The latter has no C entry operations.
    fn apply_execution_if_within(
        &self,
        enclosing: &[&ExecutionSplit<'a>],
        condition: &SyntaxProposition,
        then_steps: &[ProofStep],
        else_steps: &[ProofStep],
    ) -> Result<Proof<'a>, ClickError> {
        if self.proof.frontier_is_execution_branch(condition)? {
            return self
                .apply_execution_branch_within(enclosing, condition, then_steps, else_steps);
        }
        let (split, record) = self.proof.split_focused_execution_if(condition.clone())?;
        let (advanced, route) =
            interpret_execution_pair(split, [then_steps, else_steps], |cursor, side, steps| {
                cursor
                    .focus_execution_if_arm(&record, side)?
                    .driver()
                    .apply_execution_steps_within(enclosing, steps)
                    .map(Some)
            })?;
        match route {
            PairRoute::Complete => advanced.join_focused_execution_if_terminal(&record),
            PairRoute::Resume(side) => advanced.resume_after_departure(&record, side, None),
            PairRoute::Join => advanced.join_focused_if(
                &record.marker,
                record.split,
                record.arm_branches,
                condition.clone(),
            ),
        }
    }

    fn apply_execution_branch_within(
        &self,
        enclosing: &[&ExecutionSplit<'a>],
        condition: &SyntaxProposition,
        then_steps: &[ProofStep],
        else_steps: &[ProofStep],
    ) -> Result<Proof<'a>, ClickError> {
        let (split, record) = self.proof.split_focused_execution_branch()?;
        let mut arm_enclosing = enclosing.to_vec();
        arm_enclosing.push(&record);
        let (advanced, route) = interpret_execution_pair(
            split,
            [then_steps, else_steps],
            |cursor, take_then, steps| {
                if record.arm_id(take_then).is_none() {
                    if !steps.is_empty() {
                        return Err(self.proof.step_error(format!(
                            "expanded execution {} arm is nonempty, but the checked C branch is infeasible",
                            if take_then { "then" } else { "else" },
                        )));
                    }
                    return Ok(None);
                }
                cursor
                    .driver()
                    .apply_focused_expanded_execution_arm(
                        &arm_enclosing,
                        take_then,
                        condition,
                        steps,
                    )
                    .map(Some)
            },
        )?;
        if let PairRoute::Resume(side) = route {
            return advanced
                .focus_split_arm(&record, side)?
                .resume_execution_after_departure(&record, side, None);
        }
        advanced.join_focused_execution_split(&record, false, None)
    }

    /// Applies an already-expanded logical C branch as one audited structural
    /// Proof transition. Source syntax supplies only its condition and simple
    /// arm operations; the split, entry validation, focused branch successors, and
    /// join remain owned by this Proof lineage.
    pub(in crate::surface::proof) fn apply_expanded_execution_if(
        &self,
        condition: &SyntaxProposition,
        then_steps: &[ProofStep],
        else_steps: &[ProofStep],
    ) -> Result<Proof<'a>, ClickError> {
        self.apply_execution_branch_within(&[], condition, then_steps, else_steps)
    }
}
