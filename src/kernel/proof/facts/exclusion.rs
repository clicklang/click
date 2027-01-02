//! Selected contraposition of separate_restrict. No ownership is produced.
use super::*;
use crate::kernel::functions::quantity_exclusion::{parts_overlap, separated_peer};

impl PureFactStore {
    fn guarded_part(&self, guard: &Proposition) -> Option<(&Resource, &Resource)> {
        let Proposition::Implies(_, part) = self.guarded_parts.get(guard)?.as_ref() else {
            return None;
        };
        let Proposition::ResourceContains { parent, child } = part.as_ref() else {
            return None;
        };
        Some((parent, child))
    }

    /// For a nonnegative count, zero is exactly the negation of positivity.
    /// Preserve the original operands, including the version of any read.
    fn excluded_guard(&self, goal: &Proposition) -> Option<Proposition> {
        if let Proposition::Not(guard) = goal {
            return Some(crate::kernel::clone_proposition_iteratively(guard));
        }
        let Proposition::ConditionIs(condition, true) = goal else {
            return None;
        };
        let (MachineIntegerType::Int32, CompareRelation::Equal, [a, b]) =
            condition.producer_view().comparison()?
        else {
            return None;
        };
        let (zero, count) = if b.word32_constant() == Some(0) {
            (b, a)
        } else if a.word32_constant() == Some(0) {
            (a, b)
        } else {
            return None;
        };
        let compare = |relation| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    MachineIntegerType::Int32,
                    relation,
                    [zero, count],
                ),
                true,
            )
        };
        self.contains(&compare(CompareRelation::LessEqual))
            .then(|| compare(CompareRelation::LessThan))
    }

    /// Check the contrapositive of separate_restrict for the selected
    /// guards. Their implications supply the two containments under the
    /// joint hypothesis. Never add either containment to the branch.
    pub(in crate::kernel::proof) fn proves_exclusion(
        &self,
        goal: &Proposition,
        state: Option<&ExecutionState>,
        definitions: &[CompositeResourceDefinition],
    ) -> bool {
        !self.guarded_parts.is_empty() && self.check_exclusion(goal, state, definitions).is_some()
    }

    fn check_exclusion(
        &self,
        goal: &Proposition,
        state: Option<&ExecutionState>,
        definitions: &[CompositeResourceDefinition],
    ) -> Option<()> {
        let denied = match goal {
            Proposition::Not(body) => Some(body.as_ref()),
            Proposition::Implies(body, conclusion)
                if **conclusion
                    == Proposition::condition_is(StoredConditionTerm::constant(false), true) =>
            {
                Some(body.as_ref())
            }
            _ => None,
        };
        let ((a, x), second) = match (denied, goal) {
            (Some(Proposition::And(p, q)), _) => {
                (self.guarded_part(p)?, Some(self.guarded_part(q)?))
            }
            (Some(p), _) => (self.guarded_part(p)?, None),
            (None, Proposition::Or(p, q)) => (
                self.guarded_part(&self.excluded_guard(p)?)?,
                Some(self.guarded_part(&self.excluded_guard(q)?)?),
            ),
            _ => (self.guarded_part(&self.excluded_guard(goal)?)?, None),
        };
        let separate = |left: &Resource, right: &Resource| Proposition::ResourceSeparate {
            left: Box::new(left.clone()),
            right: Box::new(right.clone()),
        };
        let y = if let Some((b, y)) = second {
            let premise = separate(a, b);
            if !self.contains(&premise) && !self.contains(&separate(b, a)) {
                self.with_selected_held_resource_separation(&premise, state?)
                    .contains(&premise)
                    .then_some(())?;
            }
            y
        } else {
            // The other side contains itself by reflexivity.
            separated_peer(a, self.assumptions())?
        };
        (self.contains(&Proposition::Not(Box::new(separate(x, y))))
            || self.contains(&Proposition::Not(Box::new(separate(y, x))))
            || parts_overlap(x, y, definitions, state, self.assumptions()))
        .then_some(())
    }
}
