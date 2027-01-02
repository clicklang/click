//! Separation of a call's new ownership from its retained input frame.
//! The output partition itself is checked independently of this boundary.
use super::*;

const CONFLICT: &str = "a call cannot produce memory still held by its caller";

enum Evidence {
    // No application site at which a goal can be discharged.
    Validation,
    // The rule already places the entire partition beside the frame.
    LocalRule,
    // Siblings are certified, but the call can import new storage.
    JointOutputs,
    // Only explicit transfers carry evidence.
    Description,
}

pub(super) struct ReturnAdmission<'a> {
    frame: &'a ResourceContext,
    definitions: &'a [CompositeResourceDefinition],
    assumptions: &'a PureFactContext,
    evidence: Evidence,
    goals: Vec<Proposition>,
}

impl<'a> ReturnAdmission<'a> {
    pub(super) fn new(
        frame: &'a ResourceContext,
        interface: &'a FunctionContractInterface,
        composition: ReturnResourceComposition<'_>,
        assumptions: &'a PureFactContext,
    ) -> Self {
        Self {
            frame,
            definitions: interface.composite_resource_definitions(),
            assumptions,
            evidence: match composition {
                ReturnResourceComposition::ApplyTransfers(_) => Evidence::Description,
                ReturnResourceComposition::FramedTransfers { .. }
                    if interface.resource_transfer_rule.may_acquire =>
                {
                    Evidence::JointOutputs
                }
                ReturnResourceComposition::FramedTransfers { .. } => Evidence::LocalRule,
                _ => Evidence::Validation,
            },
            goals: Vec::new(),
        }
    }

    /// Entry borrows, consumed cells and fresh allocations carry their own
    /// receipts. Only new descriptions reach here. A local Hoare rule also
    /// certifies the entire return beside the caller's frame in one step.
    pub(super) fn produced(
        &mut self,
        fact: &ResourceFact,
        body: Option<&mixed_return_resources::ConstructedReturnBody>,
        state: &ExecutionState,
    ) -> Result<(), RuntimeError> {
        let joint = match self.evidence {
            Evidence::LocalRule | Evidence::Validation => return Ok(()),
            Evidence::JointOutputs => true,
            Evidence::Description => false,
        };
        if self.frame.is_empty() {
            return Ok(());
        }
        if let Some(range) = fact.memory_own_range() {
            return self.range(range, joint);
        }
        let Some(body) = body else {
            return Ok(());
        };
        for piece in body.escrow_boundary() {
            if let Some(range) = piece.memory_own_range() {
                self.range(range, joint)?;
            } else if let Resource::Composite { name, .. } = piece.resource()
                && !piece.has_proven_zero_quantity(self.assumptions)
                && has_storage(name, self.definitions)
            {
                // A checked rule supplies separation for the folded remainder.
                // An external description must bound all of its storage.
                let projection =
                    OwnedFootprintDerivation::new(self.definitions, state, self.assumptions);
                let ranges = if joint {
                    projection.unit_footprint(&piece).map(|unit| unit.required)
                } else {
                    projection.derive(&piece)
                }
                .ok_or_else(|| RuntimeError::FunctionContract("unknown return footprint".into()))?;
                for range in ranges {
                    self.range(&range, true)?;
                }
            }
        }
        Ok(())
    }

    /// Validation and body checks have no caller proof context. They must
    /// establish the boundary immediately or refuse the construction.
    pub(super) fn pending(&mut self) -> Option<&mut Vec<Proposition>> {
        (!matches!(self.evidence, Evidence::Validation)).then_some(&mut self.goals)
    }

    pub(super) fn into_obligations(self) -> Vec<ProofObligation> {
        self.goals
            .into_iter()
            .map(|goal| ProofObligation::verification_condition(goal).with_context(CONFLICT))
            .collect()
    }

    /// Ordinary description admission already checks the flat frontier.
    /// A constructed partition or an opaque cut exposes additional ranges.
    fn range(&mut self, range: &MemoryRange, check_flat: bool) -> Result<(), RuntimeError> {
        crate::instrumentation::record_deterministic_work(1);
        if range.is_unnamed_footprint() {
            if !self.frame.has_return_address(self.assumptions) {
                return Ok(());
            }
            return Err(RuntimeError::FunctionContract(
                "cannot establish separation of returned memory".into(),
            ));
        }
        let assumptions = self.assumptions;
        let frame = self.frame;
        if range.is_empty_under(assumptions) {
            return Ok(());
        }
        if frame
            .intersecting_borrowed_view(range, assumptions)
            .is_some()
        {
            return Err(RuntimeError::FunctionContract(CONFLICT.into()));
        }
        if check_flat
            && frame
                .check_return_boundary(
                    &[ResourceFact::own_memory(range.clone())],
                    assumptions,
                    self.pending(),
                )
                .map_err(resource_context_runtime_error)?
                .is_some()
        {
            return Err(RuntimeError::FunctionContract(CONFLICT.into()));
        }
        // Name the entire folded boundary at each address key. The prover
        // can restrict it, but execution never opens a candidate owner.
        let start = range.start_pointer();
        let mut blocks = BTreeSet::from([start.base.clone(), range.base().base.clone()]);
        blocks.extend(
            assumptions
                .kept_frame_address_keys(&start)
                .into_iter()
                .map(|key| key.base.clone()),
        );
        for block in blocks {
            if let Some(held) = frame.folded_boundary(&block) {
                // A declaration with an empty body exposes no storage.
                if let Resource::Composite { name, .. } = &held
                    && !has_storage(name, self.definitions)
                {
                    continue;
                }
                self.goals.push(Proposition::ResourceSeparate {
                    left: Box::new(Resource::Memory(range.clone())),
                    right: Box::new(held),
                });
            }
        }
        Ok(())
    }
}
