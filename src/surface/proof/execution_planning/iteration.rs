//! Source-order certificate construction for a checked loop iteration.
//! The driver records each arm in a separate block. Leaves reserve their
//! closer slot before the loop rule knows the invariant obligations.
//! An arena keeps assembly iterative even for a long automatic walk.
use super::*;

#[derive(Default)]
pub(in crate::surface::proof) struct IterationProof {
    blocks: Vec<Block>,
    current: usize,
    leaves: Vec<usize>,
}

#[derive(Default)]
struct Block {
    start: usize,
    // Parent block, certificate step and arm number, independent of facts.
    parent: Option<(usize, usize, usize)>,
    len: usize,
    items: Vec<Item>,
}
enum Item {
    Steps(Vec<ProofStep>),
    IterationSplit(Box<IterationSplit>, usize),
    Closer(usize),
}

pub(in crate::surface::proof) enum IterationSplit {
    Logical(ProofCaseCondition, Option<Vec<ProofAssertion>>),
    Match(Arc<ProofMatch>),
    Branch(Option<Vec<ProofAssertion>>),
    Switch(Vec<Option<i64>>, Option<Vec<ProofAssertion>>),
    Outcomes(Option<Vec<ProofAssertion>>, [Option<String>; 2]),
    Otherwise,
    Scope(OpenTarget),
}

#[derive(Clone, Copy)]
pub(in crate::surface::proof) struct IterationArms {
    parent: usize,
    first: usize,
}

impl IterationProof {
    pub(in crate::surface::proof) fn new() -> Self {
        Self {
            blocks: vec![Block::default()],
            current: 0,
            leaves: Vec::new(),
        }
    }

    pub(in crate::surface::proof) fn cursor(&self) -> usize {
        self.current
    }
    pub(in crate::surface::proof) fn focus(&mut self, id: usize) {
        self.current = id;
    }

    pub(in crate::surface::proof) fn capture(
        &mut self,
        proof: &Proof<'_>,
    ) -> Result<(), ClickError> {
        let block = &mut self.blocks[self.current];
        let steps = proof.path_suffix(block.start)?;
        block.start += steps.len();
        block.len += steps.len();
        if !steps.is_empty() {
            block.items.push(Item::Steps(steps));
        }
        Ok(())
    }

    pub(in crate::surface::proof) fn finish(
        &mut self,
        proof: &Proof<'_>,
    ) -> Result<(), ClickError> {
        self.capture(proof)?;
        self.blocks[self.current].len += 1;
        self.blocks[self.current]
            .items
            .push(Item::Steps(vec![ProofStep::Finish]));
        Ok(())
    }

    pub(in crate::surface::proof) fn leaf(
        &mut self,
        proof: &Proof<'_>,
        slot: usize,
    ) -> Result<(), ClickError> {
        self.capture(proof)?;
        self.reserve_leaf(self.current, slot);
        Ok(())
    }

    fn reserve_leaf(&mut self, block: usize, slot: usize) {
        debug_assert_eq!(self.leaves.len(), slot);
        self.leaves.push(block);
        self.blocks[block].items.push(Item::Closer(slot));
    }

    pub(in crate::surface::proof) fn return_route(&self, slot: usize) -> Vec<(usize, usize)> {
        let mut block = self.leaves[slot];
        let mut route = Vec::new();
        while let Some((parent, offset, side)) = self.blocks[block].parent {
            route.push((offset, side));
            block = parent;
        }
        route.reverse();
        route
    }

    fn locate_children(
        &mut self,
        first: usize,
        width: usize,
        kind: &IterationSplit,
    ) -> Result<(), ClickError> {
        let parent = &mut self.blocks[self.current];
        let (offset, start) = if matches!(kind, IterationSplit::Otherwise) {
            let Some(Item::Steps(steps)) = parent.items.last() else {
                return Err(ClickError::new("finishing guard lost its loop step"));
            };
            let Some(ProofStep::Loop(clause)) = steps.last() else {
                return Err(ClickError::new("finishing guard lost its loop"));
            };
            (
                parent.len - 1,
                1 + clause
                    .otherwise_proof
                    .as_ref()
                    .map_or(0, |proof| proof.steps().len()),
            )
        } else {
            parent.len += 1;
            (parent.len - 1, 0)
        };
        for side in 0..width {
            self.blocks[first + side].parent = Some((self.current, offset, side));
            self.blocks[first + side].len = start;
        }
        Ok(())
    }

    pub(in crate::surface::proof) fn split(
        &mut self,
        proof: &Proof<'_>,
        kind: IterationSplit,
    ) -> Result<IterationArms, ClickError> {
        self.capture(proof)?;
        let width = match &kind {
            IterationSplit::Match(source) => source.arms.len(),
            IterationSplit::Switch(labels, _) => labels.len(),
            IterationSplit::Otherwise | IterationSplit::Scope(_) => 1,
            _ => 2,
        };
        let first = self.blocks.len();
        self.blocks.resize_with(first + width, Block::default);
        self.locate_children(first, width, &kind)?;
        self.blocks[self.current]
            .items
            .push(Item::IterationSplit(Box::new(kind), first));
        Ok(IterationArms {
            parent: self.current,
            first,
        })
    }

    pub(in crate::surface::proof) fn enter(
        &mut self,
        arms: IterationArms,
        index: usize,
        proof: &Proof<'_>,
    ) -> Result<(), ClickError> {
        self.current = arms.first + index;
        self.blocks[self.current].start = proof.path_step_count()?;
        Ok(())
    }

    pub(in crate::surface::proof) fn excluded(
        &mut self,
        arms: IterationArms,
        index: usize,
        proof: &ProofCertificate,
    ) {
        self.blocks[arms.first + index]
            .items
            .push(Item::Steps(proof.steps().to_vec()));
    }

    pub(in crate::surface::proof) fn resume(
        &mut self,
        arms: IterationArms,
        proof: &Proof<'_>,
    ) -> Result<(), ClickError> {
        self.current = arms.parent;
        self.blocks[self.current].start = proof.path_step_count()?;
        Ok(())
    }

    pub(in crate::surface::proof) fn build(
        self,
        mut closers: Vec<Option<Vec<ProofStep>>>,
    ) -> Result<ProofCertificate, ClickError> {
        let mut done = vec![None; self.blocks.len()];
        for (id, block) in self.blocks.into_iter().enumerate().rev() {
            let mut steps = Vec::new();
            for item in block.items {
                crate::instrumentation::record_deterministic_work(1);
                match item {
                    Item::Steps(part) => steps.extend(part),
                    Item::Closer(index) => steps.extend(
                        closers[index]
                            .take()
                            .ok_or_else(|| ClickError::new("iteration lost a back-edge proof"))?,
                    ),
                    Item::IterationSplit(kind, first) => {
                        let mut child = |i: usize| {
                            done[first + i]
                                .take()
                                .expect("child block completed before its parent")
                        };
                        let step = match *kind {
                            IterationSplit::Logical(condition, ensuring) => {
                                condition.step(ensuring, child(0), child(1))
                            }
                            IterationSplit::Switch(labels, ensuring) => ProofStep::Dispatch {
                                arms: (0..labels.len()).map(&mut child).collect(),
                                labels: DispatchLabels::Switch(labels),
                                ensuring,
                                finished: Vec::new(),
                            },
                            IterationSplit::Branch(ensuring) => ProofStep::Branch {
                                ensuring,
                                then_proof: Box::new(child(0)),
                                else_proof: Box::new(child(1)),
                            },
                            IterationSplit::Outcomes(ensuring, payload_bindings) => {
                                ProofStep::CallOutcomes {
                                    ensuring,
                                    payload_bindings,
                                    returned_proof: Box::new(child(0)),
                                    threw_proof: Box::new(child(1)),
                                }
                            }
                            IterationSplit::Match(source) => {
                                let arms = source
                                    .arms
                                    .iter()
                                    .enumerate()
                                    .map(|(i, arm)| {
                                        let proof = child(i);
                                        CertificateInductionArm {
                                            leaves_join: matches!(
                                                proof.steps().first(),
                                                Some(ProofStep::Finish)
                                            ),
                                            type_name: arm.type_name.clone(),
                                            variant: arm.variant.clone(),
                                            bindings: arm.bindings.clone(),
                                            proof: Box::new(proof),
                                        }
                                    })
                                    .collect();
                                ProofStep::Match {
                                    scrutinee: source.scrutinee.clone(),
                                    ensuring: source.ensuring.clone(),
                                    arms,
                                    continuation: None,
                                }
                            }
                            IterationSplit::Scope(resource) => ProofStep::Open {
                                resource,
                                proof: Box::new(child(0)),
                                deferred_tail: None,
                            },
                            IterationSplit::Otherwise => {
                                let Some(ProofStep::Loop(clause)) = steps.last_mut() else {
                                    return Err(ClickError::new("finishing guard lost its loop"));
                                };
                                let body = clause.otherwise_proof.as_mut().ok_or_else(|| {
                                    ClickError::new("finishing guard lost its prefix")
                                })?;
                                body.steps_mut().push(ProofStep::Finish);
                                body.steps_mut().extend(child(0).into_steps());
                                continue;
                            }
                        };
                        steps.push(step);
                    }
                }
            }
            done[id] = Some(ProofCertificate::from_validated_steps(steps));
        }
        Ok(done[0].take().expect("iteration root"))
    }
}
