//! What a resource covered when it was opened, compared with what it covers
//! when it is folded or closed again.
//!
//! Folding starts a new stretch ([`super::held_since`]), because the body can
//! have been written while it was open. When the body given back covers the
//! bytes the opening exposed, the fold says so with ordinary `contains` facts
//! between the two descriptions, and a `separate` or `contains` fact about the
//! old one carries over in checking. The description itself never depends on
//! what is known.
use super::{
    CompositeResourceDefinition, ExecutionState, Proposition, PureFactContext, Resource,
    ResourceArguments, ResourceFact, StateDescription,
};
use crate::persistent::PersistentSet;
use std::sync::Arc;

/// The family and arguments an opening is filed under. This only nominates a
/// record: what the record says is true of the resource it describes, whatever
/// is folded.
pub(super) type OpenedKey = (String, ResourceArguments);

#[derive(Clone, Debug)]
pub(in crate::kernel) struct OpenedExtent {
    /// The opened resource, described in the state it was opened in.
    pub(super) resource: Resource,
    /// The same bytes as `resource`, described where they were opened again:
    /// the body around it can have been exposed with any of these.
    pub(super) reopened: PersistentSet<Resource>,
    clauses: Arc<[BodyClause]>,
    /// Whether a program point can name `resource`. A fact is stated only
    /// about one that can be written down; the body around an unnamed one
    /// still compares by this record.
    pub(super) named: bool,
    folded: Option<FoldedExtent>,
}

/// The resource last folded where an opening was on file, and which of the two
/// covers the other.
#[derive(Clone, Debug)]
struct FoldedExtent {
    resource: Resource,
    within_opened: bool,
    covers_opened: bool,
}

impl OpenedExtent {
    /// This opening, on file where `earlier` was. An unnamed one that covers
    /// what `earlier` did takes its place under its description, so what was
    /// covered then still compares with what is folded next.
    pub(super) fn filed_over(self, earlier: Option<&Arc<Self>>) -> Arc<Self> {
        let Some(earlier) = earlier.filter(|_| !self.named) else {
            return Arc::new(self);
        };
        let same = earlier.folded.as_ref().is_some_and(|folded| {
            folded.within_opened && folded.covers_opened && folded.resource == self.resource
        });
        if same {
            Arc::new(Self {
                clauses: self.clauses,
                reopened: earlier.reopened.with_value(self.resource),
                folded: None,
                ..(**earlier).clone()
            })
        } else if earlier.named {
            earlier.clone()
        } else {
            Arc::new(self)
        }
    }

    pub(super) fn folded_as(&self, resource: &Resource) -> bool {
        self.folded
            .as_ref()
            .is_some_and(|folded| folded.resource == *resource)
    }

    /// Whether this record says `outer` covers `inner`.
    fn relates(&self, outer: &Resource, inner: &Resource) -> bool {
        let opened =
            |resource: &Resource| self.resource == *resource || self.reopened.contains(resource);
        self.folded.as_ref().is_some_and(|folded| {
            (folded.within_opened && opened(outer) && folded.resource == *inner)
                || (folded.covers_opened && folded.resource == *outer && opened(inner))
        })
    }
}

/// One clause of a body: whether it is a view, and what it covers, described
/// in the state the body was evaluated in.
type BodyClause = (bool, Resource);

/// [`opened_key`], or `None` when `resource` hides a pointer. Its description
/// does not say what it covers, since instances with equal arguments can hide
/// different pointers, so no fact is stated about it.
fn stated_key(
    resource: &Resource,
    definitions: &[CompositeResourceDefinition],
) -> Option<OpenedKey> {
    opened_key(resource)
        .filter(|(name, _)| !crate::kernel::declared_resource_hides_pointer(name, definitions))
}

fn opened_key(resource: &Resource) -> Option<OpenedKey> {
    match resource.undescribed() {
        Resource::Composite { name, arguments } => Some((name, arguments)),
        Resource::Instance(instance) => Some((instance.name().to_string(), instance.arguments)),
        _ => None,
    }
}

/// `body` as `state` describes it, or `None` when a clause covers something
/// other than one memory range or one named resource.
fn described_clauses<'a>(
    body: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &StateDescription,
) -> Option<Arc<[BodyClause]>> {
    body.into_iter()
        .map(|clause| {
            crate::instrumentation::record_deterministic_work(1);
            let single = match (clause.resource(), clause) {
                (Resource::Memory(_), _) => true,
                (
                    Resource::Composite { .. } | Resource::Instance(_),
                    ResourceFact::Own(_, count),
                ) => count.as_const() == Some(1),
                (Resource::Composite { .. } | Resource::Instance(_), _) => true,
                _ => false,
            };
            single.then(|| {
                let resource = clause.resource().described_in(definitions, state);
                (clause.is_view(), resource)
            })
        })
        .collect()
}

/// Whether each clause of `inner` lies within the clause of `outer` in the
/// same place, by `facts` or an opening `state` has on file. One indexed
/// question per clause.
fn clauses_within(
    outer: &[BodyClause],
    inner: &[BodyClause],
    state: &ExecutionState,
    facts: &PureFactContext,
) -> bool {
    outer.len() == inner.len()
        && outer.iter().zip(inner).all(|(outer, inner)| {
            crate::instrumentation::record_deterministic_work(1);
            outer.0 == inner.0
                && match (&outer.1, &inner.1) {
                    (Resource::Memory(outer), Resource::Memory(inner)) => {
                        crate::kernel::memory_range_covers(outer, inner, facts)
                    }
                    (outer, inner) => {
                        outer == inner
                            || opened_key(inner)
                                .and_then(|key| state.opened_extent(&key))
                                .is_some_and(|opened| opened.relates(outer, inner))
                            || facts.contains_assumed_exact(&contains(outer, inner))
                    }
                }
        })
}

fn contains(parent: &Resource, child: &Resource) -> Proposition {
    Proposition::ResourceContains {
        parent: Box::new(parent.clone()),
        child: Box::new(child.clone()),
    }
}

impl ExecutionState {
    /// Remember that opening `resource`, held in `before`, exposed `body`. This
    /// state is `before` with the resource open. The cost is the body.
    pub fn remember_opened_extent<'a>(
        &mut self,
        before: &Self,
        resource: &Resource,
        body: impl IntoIterator<Item = &'a ResourceFact>,
        definitions: &[CompositeResourceDefinition],
    ) {
        self.keep_held_since_over_rewrite(before);
        let Some(key) = stated_key(resource, definitions) else {
            return;
        };
        let described = resource.described_in(definitions, &before.description());
        if described.moment().is_none() {
            return;
        }
        let Some(clauses) = described_clauses(body, definitions, &self.description()) else {
            return;
        };
        self.file_opened_extent(
            key,
            OpenedExtent {
                resource: described,
                clauses,
                reopened: PersistentSet::default(),
                named: true,
                folded: None,
            },
        );
    }

    /// What folding `resource` from `body` says of the bytes it covered when it
    /// was last opened. `before` is the state the body is held in and this one
    /// holds the folded resource. The cost is the body.
    pub fn extents_kept_since_opened<'a>(
        &mut self,
        before: &Self,
        resource: &Resource,
        body: impl IntoIterator<Item = &'a ResourceFact>,
        definitions: &[CompositeResourceDefinition],
        assumptions: &PureFactContext,
    ) -> Vec<Proposition> {
        self.keep_held_since_over_rewrite(before);
        let Some((key, opened)) = stated_key(resource, definitions).and_then(|key| {
            before
                .opened_extent(&key)
                .cloned()
                .map(|opened| (key, opened))
        }) else {
            return Vec::new();
        };
        let folded = resource.described_in(definitions, &self.description());
        if folded == opened.resource {
            return Vec::new();
        }
        let Some(clauses) = described_clauses(body, definitions, &before.description()) else {
            return Vec::new();
        };
        let within_opened = clauses_within(&opened.clauses, &clauses, before, assumptions);
        let covers_opened = clauses_within(&clauses, &opened.clauses, before, assumptions);
        let mut kept = Vec::new();
        if opened.named && within_opened {
            kept.push(contains(&opened.resource, &folded));
        }
        if opened.named && covers_opened {
            kept.push(contains(&folded, &opened.resource));
        }
        // What the body gained is not in the old resource, so a fact about the
        // new one needs its parts. An instance folded into it has no name now.
        let named_parts = clauses
            .iter()
            .all(|(_, part)| !matches!(part, Resource::Instance(_)));
        if !within_opened
            && named_parts
            && let Some(parts) = clauses
                .iter()
                .map(|(_, part)| part.clone())
                .reduce(Resource::star)
        {
            kept.push(contains(&parts, &folded));
        }
        self.put_opened_extent(
            key,
            Arc::new(OpenedExtent {
                folded: Some(FoldedExtent {
                    resource: folded,
                    within_opened,
                    covers_opened,
                }),
                ..opened
            }),
        );
        kept
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/primitives/opened_extent.rs");
}
