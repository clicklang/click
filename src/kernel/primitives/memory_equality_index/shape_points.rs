//! Token, composite and iterated-clause candidates attached to the graph's
//! classes of their first argument: an address class, or the class of a value
//! that is no pointer.
use super::*;
use crate::kernel::ResourceFieldRoot;

/// A token's or composite's family, name and arity, and whether the entry
/// is owned: an owned requirement is met only by an owner, so owners have
/// their own bucket. An iterated clause's owner label takes no part in its
/// equality, so its shape is the family alone.
type Shape = (ResourceFamily, String, usize, bool);

pub(super) fn payload_is_empty(storage: &ResourceContextStorage) -> bool {
    storage.index.memory_by_block.is_empty()
        && storage.index.exact_shapes.is_empty()
        && storage.index.iterated_by_block.is_empty()
}

/// The argument a fact is filed under.
#[derive(Clone, Copy)]
enum ShapeArgument<'a> {
    Pointer(&'a Address),
    Value(ResourceFieldRoot<'a>),
}

impl ShapeArgument<'_> {
    fn class(self, graph: &EqualityGraph) -> Option<u64> {
        match self {
            Self::Pointer(pointer) => graph.address_class(pointer),
            Self::Value(value) => Some(graph.value_class(value)),
        }
    }
}

fn shape_argument(fact: &ResourceFact) -> Option<(Shape, ShapeArgument<'_>)> {
    // An iterated clause is filed under its element base's class, so a
    // requirement whose base is a different term proven equal (an `old(...)`
    // argument beside a loop-head read) finds it with one class lookup.
    if let Resource::Iterated(iterated) = fact.resource() {
        return Some((
            (fact.family(), String::new(), 0, fact.is_own()),
            ShapeArgument::Pointer(&iterated.element_base),
        ));
    }
    let (Resource::Token { name, arguments } | Resource::Composite { name, arguments }) =
        fact.resource()
    else {
        return None;
    };
    let argument = match arguments.pointer(0) {
        Some(pointer) => ShapeArgument::Pointer(pointer.address()),
        None => ShapeArgument::Value(arguments.root(0)?),
    };
    Some((
        (fact.family(), name.clone(), arguments.len(), fact.is_own()),
        argument,
    ))
}

#[derive(Clone, Default)]
struct Bucket {
    weight: usize,
    shapes: PersistentMap<Shape, ResourceEntryIds>,
}

#[derive(Clone, Default)]
pub(super) struct ShapePoints {
    classes: PersistentMap<u64, Bucket>,
    entries: PersistentMap<ResourceEntryId, u64>,
}

pub(super) struct RegisteredShape {
    shape: Shape,
    class: Option<u64>,
}

impl ShapePoints {
    pub(super) fn register(fact: &ResourceFact, graph: &EqualityGraph) -> Option<RegisteredShape> {
        let (shape, argument) = shape_argument(fact)?;
        Some(RegisteredShape {
            shape,
            class: argument.class(graph),
        })
    }

    pub(super) fn merge(&mut self, moved: u64, kept: u64) {
        let Some(mut smaller) = self.classes.get(&moved).cloned() else {
            return;
        };
        self.classes.remove(&moved);
        let mut larger = self.classes.get(&kept).cloned().unwrap_or_default();
        if larger.weight < smaller.weight {
            std::mem::swap(&mut larger, &mut smaller);
        }
        for (shape, entries) in smaller.shapes.iter() {
            let mut combined = larger.shapes.get(shape).cloned().unwrap_or_default();
            for entry in entries.iter() {
                crate::instrumentation::record_deterministic_work(1);
                combined = combined.with_value(*entry);
            }
            larger.shapes.insert(shape.clone(), combined);
        }
        larger.weight += smaller.weight;
        self.classes.insert(kept, larger);
    }

    pub(super) fn update(
        &mut self,
        entry: ResourceEntryId,
        insert: bool,
        registered: RegisteredShape,
        graph: &EqualityGraph,
    ) {
        let RegisteredShape { shape, class } = registered;
        let class = if insert {
            let Some(class) = class.map(|id| graph.address_class_root(id)) else {
                return;
            };
            self.entries.insert(entry, class);
            class
        } else {
            let Some(class) = self.entries.get(&entry).copied() else {
                return;
            };
            self.entries.remove(&entry);
            graph.address_class_root(class)
        };
        let mut bucket = self.classes.get(&class).cloned().unwrap_or_default();
        let entries = bucket.shapes.get(&shape).cloned().unwrap_or_default();
        let entries = if insert {
            bucket.weight += 1;
            entries.with_value(entry)
        } else {
            bucket.weight -= 1;
            entries.without_value(&entry)
        };
        if entries.is_empty() {
            bucket.shapes.remove(&shape);
        } else {
            bucket.shapes.insert(shape, entries);
        }
        if bucket.weight == 0 {
            self.classes.remove(&class);
        } else {
            self.classes.insert(class, bucket);
        }
    }
}

impl ResourceContext {
    /// Published inputs use class payloads; a raw, unpublished composition
    /// retains its structural index and is never registered by a lookup.
    /// An iterated requirement is looked up at its element base's class.
    pub(in crate::kernel::primitives) fn class_shape_candidates(
        &self,
        fact: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Option<ResourceEntryIds> {
        self.indexed_shape_candidates(fact, assumptions, true)
    }

    pub(in crate::kernel::primitives) fn class_view_candidates(
        &self,
        fact: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Option<ResourceEntryIds> {
        self.indexed_shape_candidates(fact, assumptions, false)
    }

    fn indexed_shape_candidates(
        &self,
        fact: &ResourceFact,
        assumptions: &PureFactContext,
        include_owners: bool,
    ) -> Option<ResourceEntryIds> {
        let (shape, argument) = shape_argument(fact)?;
        // Before publication no fact has a class, so there is nothing to
        // register a value for.
        if matches!(argument, ShapeArgument::Value(_)) && !self.memory_equalities_published() {
            return None;
        }
        let registered = std::cell::Cell::new(None);
        let (graph, query) = match argument {
            ShapeArgument::Pointer(pointer) => (
                graph_for_memory_query(assumptions, pointer),
                MemoryQuery::Address(pointer),
            ),
            ShapeArgument::Value(value) => (
                assumptions.equality_graph.clone(),
                MemoryQuery::Value(value, &registered),
            ),
        };
        let index = self.pair_memory_equalities_in_graph(graph, false, Some(query));
        if !index.points_initialized {
            return None;
        }
        let class = match registered.get() {
            Some(id) => index.graph.address_class_root(id),
            None => argument.class(&index.graph)?,
        };
        let bucket = index.shapes.classes.get(&class);
        let entries = |shape: &Shape| {
            bucket
                .and_then(|bucket| bucket.shapes.get(shape))
                .cloned()
                .unwrap_or_default()
        };
        // An owner supplies a view too, so a view looks in both buckets.
        let mut found = entries(&shape);
        if include_owners && !fact.is_own() {
            let (family, name, arity, _) = shape;
            for entry in entries(&(family, name, arity, true)).iter() {
                crate::instrumentation::record_deterministic_work(1);
                found = found.with_value(*entry);
            }
        }
        Some(found)
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/memory_equality_index/shape_points.rs");
}
