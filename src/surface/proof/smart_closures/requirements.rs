//! Distinct obligations at a single step's input. The original matcher
//! decides every duplicate and every written match in first-recorded order.
use super::*;

/// Index the alternatives in `propositions_match_after_canonical_loads`.
/// A condition can match by exact alpha identity, a closed one by truth,
/// and a word comparison by normalized operands. Keep all applicable keys.
/// Pointer reversals and conditions without keys stay in the ordered scan.
#[derive(Eq, Hash, PartialEq)]
enum RequirementKey {
    Truth(bool),
    Exact(PropositionIdentityKey),
    Word(WordComparison),
}

fn requirement_keys(mut proposition: &Proposition) -> Option<Vec<RequirementKey>> {
    // Both lockstep matching of connectives and peeling an implication
    // guard preserve the rightmost leaf. Other matches, such as a resource
    // inside its formation prerequisites, do not have a condition here.
    while let Proposition::And(_, tail)
    | Proposition::Or(_, tail)
    | Proposition::Implies(_, tail)
    | Proposition::Not(tail) = proposition
    {
        crate::instrumentation::record_deterministic_work(1);
        proposition = tail;
    }
    let Proposition::ConditionIs(condition, truth) = proposition else {
        return None;
    };
    let canonical = crate::kernel::canonical_condition_fact(proposition);
    if matches!(&canonical, Proposition::ConditionIs(c, _) if c.producer_view().pointer_addresses().is_some())
    {
        return None;
    }
    let mut keys = vec![RequirementKey::Exact(proposition_identity_key(&canonical)?)];
    if let Some(value) = closed_condition_value(condition.operand_view()) {
        keys.push(RequirementKey::Truth(value == *truth));
    }
    if let Some(word) = word_comparison(&canonical) {
        keys.push(RequirementKey::Word(word));
    }
    Some(keys)
}

#[derive(Default)]
pub(in crate::surface::proof) struct OpenRequirements<'a> {
    entries: Vec<&'a UnresolvedRequirement>,
    slots: std::collections::HashMap<RequirementKey, Vec<usize>>,
    other: Vec<usize>,
}

impl<'a> OpenRequirements<'a> {
    pub(in crate::surface::proof) fn new(
        recorded: impl IntoIterator<Item = &'a UnresolvedRequirement>,
    ) -> Self {
        let mut index = Self::default();
        let recorded = recorded.into_iter();
        if recorded.size_hint().1.is_some_and(|n| n <= 1) {
            index.entries.extend(recorded);
            return index;
        }
        for requirement in recorded {
            // An assertion can match its source's truthiness condition
            // instead of the recorded proposition.
            let keys = if requirement.assertion_condition.is_some() {
                None
            } else {
                requirement_keys(&requirement.proposition)
            };
            if index
                .first(keys.as_deref(), |i| {
                    propositions_match_after_canonical_loads(
                        &index.entries[i].proposition,
                        &requirement.proposition,
                    )
                })
                .is_some()
            {
                continue;
            }
            let slot = index.entries.len();
            if let Some(keys) = keys {
                for key in keys {
                    index.slots.entry(key).or_default().push(slot);
                }
            } else {
                index.other.push(slot);
            }
            index.entries.push(requirement);
        }
        index
    }

    pub(in crate::surface::proof) fn as_slice(&self) -> &[&'a UnresolvedRequirement] {
        &self.entries
    }

    pub(in crate::surface::proof) fn into_entries(self) -> Vec<&'a UnresolvedRequirement> {
        self.entries
    }

    /// An assertion may be compared with several written entries. Bind
    /// its positive goal once on the original proof. The matcher captures
    /// kernel goals only and keeps the index's first-occurrence order.
    pub(in crate::surface::proof) fn written_matcher(
        &self,
        proof: &Proof<'_>,
    ) -> impl Fn(&Proposition) -> Option<usize> + '_ {
        let assertions = self
            .entries
            .iter()
            .enumerate()
            .filter_map(|(i, entry)| {
                let condition = entry.assertion_condition.as_ref()?;
                let (_, (goal, _)) = proof.prepare_assertion(condition)?;
                Some((i, goal))
            })
            .collect::<std::collections::HashMap<_, _>>();
        move |lowered| {
            let keys = if self.slots.is_empty() {
                None
            } else {
                requirement_keys(lowered)
            };
            self.first(keys.as_deref(), |i| {
                let entry = self.entries[i];
                if entry.assertion_condition.is_some() {
                    assertions
                        .get(&i)
                        .is_some_and(|goal| propositions_match_after_canonical_loads(goal, lowered))
                } else {
                    lowered_states_requirement(lowered, entry)
                }
            })
        }
    }

    fn first(
        &self,
        keys: Option<&[RequirementKey]>,
        matches: impl Fn(usize) -> bool,
    ) -> Option<usize> {
        let Some(keys) = keys else {
            return (0..self.entries.len()).find(|&i| matches(i));
        };
        // Multiple keys can hit the same slot. Compare each at most
        // once and in recorded order, including unindexed requirements.
        let mut slots = self.other.clone();
        for key in keys {
            if let Some(found) = self.slots.get(key) {
                slots.extend_from_slice(found);
            }
        }
        crate::instrumentation::record_deterministic_work(slots.len());
        slots.sort_unstable();
        slots.dedup();
        slots.into_iter().find(|&i| matches(i))
    }
}
