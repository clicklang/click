//! Retained resource descriptor for active borrow backing. An exact repeated
//! reborrow stays covered by its pinned parent. Updates follow one fixed-width
//! borrow-id path, and access requirements clone only the retained descriptor.
use super::{BorrowId, MemoryRange, Resource};
use std::sync::Arc;

#[derive(Clone, Debug, Default)]
pub(super) struct ActiveFootprint(Option<Arc<Node>>);

#[derive(Debug)]
struct Node {
    resource: Resource,
    children: [Option<Arc<Node>>; 2],
    /// Whether each part is memory reached through a parameter.
    incoming: bool,
}

impl PartialEq for ActiveFootprint {
    fn eq(&self, other: &Self) -> bool {
        self.resource() == other.resource()
    }
}
impl Eq for ActiveFootprint {}
impl std::hash::Hash for ActiveFootprint {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.resource(), state);
    }
}

impl ActiveFootprint {
    pub(super) fn resource(&self) -> Resource {
        self.0
            .as_ref()
            .map_or(Resource::Emp, |node| node.resource.clone())
    }

    /// Whether all of it is memory reached through the function's parameters,
    /// which existed before any of the function's own automatic objects.
    pub(super) fn is_incoming_memory(&self) -> bool {
        self.0.as_ref().is_some_and(|node| node.incoming)
    }

    pub(super) fn with_borrow(&self, borrow: BorrowId, ranges: &[MemoryRange]) -> Self {
        let incoming = ranges
            .iter()
            .all(|range| range.base().base == super::AddressBase::ExternalArgument);
        let mut resources = ranges.iter().map(|range| Resource::Memory(range.clone()));
        let resource = resources
            .next()
            .map(|first| resources.fold(first, Resource::star));
        Self(update(
            self.0.as_ref(),
            borrow.ordinal,
            64,
            resource.as_ref().map(|resource| (resource, incoming)),
        ))
    }

    /// Whether `test` holds of each part of a borrow this footprint has and
    /// `earlier` lacks. The work is the paths of the borrows changed between.
    pub(super) fn all_added_since(
        &self,
        earlier: &Self,
        mut test: impl FnMut(&Resource) -> bool,
    ) -> bool {
        let mut pending = vec![(self.0.as_ref(), earlier.0.as_ref())];
        while let Some((node, earlier)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let Some(node) = node else { continue };
            if earlier.is_some_and(|earlier| Arc::ptr_eq(node, earlier)) {
                continue;
            }
            if let [None, None] = node.children {
                let mut parts = vec![&node.resource];
                while let Some(part) = parts.pop() {
                    crate::instrumentation::record_deterministic_work(1);
                    match part {
                        Resource::Star(pair) => parts.extend([&pair.0, &pair.1]),
                        part if !test(part) => return false,
                        _ => {}
                    }
                }
                continue;
            }
            for (side, child) in node.children.iter().enumerate() {
                pending.push((
                    child.as_ref(),
                    earlier.and_then(|earlier| earlier.children[side].as_ref()),
                ));
            }
        }
        true
    }

    pub(super) fn without_borrow(&self, borrow: BorrowId) -> Self {
        Self(update(self.0.as_ref(), borrow.ordinal, 64, None))
    }
}

fn update(
    node: Option<&Arc<Node>>,
    key: u64,
    remaining: u32,
    resource: Option<(&Resource, bool)>,
) -> Option<Arc<Node>> {
    crate::instrumentation::record_deterministic_work(1);
    if remaining == 0 {
        return resource.map(|(resource, incoming)| {
            Arc::new(Node {
                resource: resource.clone(),
                children: [None, None],
                incoming,
            })
        });
    }
    if node.is_none() && resource.is_none() {
        return None;
    }
    let mut children = node.map_or([None, None], |node| node.children.clone());
    let side = ((key >> (remaining - 1)) & 1) as usize;
    children[side] = update(children[side].as_ref(), key, remaining - 1, resource);
    let resource = match (&children[0], &children[1]) {
        (None, None) => return None,
        (Some(node), None) | (None, Some(node)) => node.resource.clone(),
        (Some(left), Some(right)) => Resource::star(left.resource.clone(), right.resource.clone()),
    };
    let incoming = children.iter().flatten().all(|child| child.incoming);
    Some(Arc::new(Node {
        resource,
        children,
        incoming,
    }))
}
