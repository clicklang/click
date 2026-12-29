//! A call's argument-only footprints. These are the results of evaluating
//! the selected definitions, never authority to spend any of their pieces.
//! A requirement still needs a supplier, and each use of a held body still
//! consumes its own supporting occurrence.
use super::*;

pub(in crate::kernel) struct CallFootprints<'a> {
    pub(super) interface: &'a FunctionContractInterface,
    pub(super) assumptions: &'a PureFactContext,
    bodies: BTreeMap<Resource, CallFootprint>,
}

pub(super) struct CallFootprint {
    /// One unit as owned, including the written multiplicities needed to
    /// check assembly. Coalescing alone would lose coincident ranges.
    pub(super) owned: Vec<ResourceFact>,
    pub(super) written: Vec<ResourceFact>,
    /// Projection happens before normalization, just as when opening a view.
    viewed: Vec<ResourceFact>,
}

impl<'a> CallFootprints<'a> {
    pub(super) fn new(
        interface: &'a FunctionContractInterface,
        assumptions: &'a PureFactContext,
    ) -> Self {
        Self {
            interface,
            assumptions,
            bodies: BTreeMap::new(),
        }
    }

    pub(super) fn implicit_definition(&self, name: &str) -> Option<&CompositeResourceDefinition> {
        self.interface
            .composite_resource_definition(name)
            .filter(|definition| {
                !definition.is_recursive()
                    && !definition.owns_population_authority()
                    && definition.witnesses().is_empty()
                    && definition.facts_are_borrow_stable()
            })
    }

    /// Only an unguarded body of owned ranges spelled entirely by the
    /// parameters can cross from the callee's entry to the caller's frame.
    /// The map lives for this transfer, under one set of equalities.
    pub(super) fn prepare(&mut self, fact: &ResourceFact, state: &ExecutionState) {
        let interface = self.interface;
        let assumptions = self.assumptions;
        let Resource::Composite { name, .. } = fact.resource() else {
            return;
        };
        if !fact.is_view() && !fact.owned_quantity_is_unit() {
            return;
        }
        let std::collections::btree_map::Entry::Vacant(slot) =
            self.bodies.entry(fact.resource().clone())
        else {
            return;
        };
        if !interface
            .composite_resource_definition(name)
            .is_some_and(CompositeResourceDefinition::has_argument_direct_body)
        {
            return;
        }
        let head = ResourceFact::own(fact.resource().clone());
        let Some((owned, mut written)) = checked_one_level_frontier(
            &head,
            interface.composite_resource_definitions(),
            state,
            assumptions,
        ) else {
            return;
        };
        let Some(views) = written
            .iter()
            .map(|child| {
                child.memory_own_range()?;
                child.shown_in_viewed_body(assumptions)
            })
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        let viewed = coalesce_written_resource_descriptions(views, assumptions);
        retain_nonempty_pieces(&mut written, assumptions);
        slot.insert(CallFootprint {
            owned,
            written,
            viewed,
        });
    }

    pub(super) fn get(&self, fact: &ResourceFact) -> Option<&CallFootprint> {
        if !fact.is_view() && !fact.owned_quantity_is_unit() {
            return None;
        }
        self.bodies.get(fact.resource())
    }

    fn children(&self, fact: &ResourceFact) -> Option<&[ResourceFact]> {
        let body = self.get(fact)?;
        Some(if fact.is_view() {
            &body.viewed
        } else {
            &body.owned
        })
    }

    pub(super) fn is_empty_body(&self, fact: &ResourceFact, state: &ExecutionState) -> bool {
        let interface = self.interface;
        let assumptions = self.assumptions;
        let Resource::Composite { name, .. } = fact.resource() else {
            return false;
        };
        if let Some(children) = self.children(fact) {
            return children.is_empty();
        }
        // A fixed positive cell settles this question even if *other*
        // members read memory. They still need the canonical state below.
        if (fact.is_view() || fact.owned_quantity_is_unit())
            && let Some(definition) = interface.composite_resource_definition(name)
            && !definition.has_conditional_body()
            && definition.matched.is_none()
            && definition.has_fixed_exclusive_memory()
        {
            return false;
        }
        expand_all_composite_resource_facts(
            &ResourceContext::new_with_equalities(assumptions).unchecked_with_fact(fact.clone()),
            interface.composite_resource_definitions(),
            &state.program_point(),
            assumptions,
        )
        .is_some_and(|expanded| expanded.is_empty())
    }

    /// Install into the current partition, in the usual root order. Keep
    /// occurrence-specific borrow dependencies on the ordinary opening path.
    pub(super) fn open(
        &self,
        context: &ResourceContext,
        fact: &ResourceFact,
    ) -> Option<ResourceContext> {
        let children = self.children(fact)?;
        let source = context.first_exact_occurrence(fact)?;
        if context.borrow_dependency(source).is_some() {
            return None;
        }
        let frame = context
            .clone()
            .without_exact_representation_for_occurrence(source)?;
        Some(
            ResourceContext::install_held_composite_body(
                HeldCompositeBody {
                    source,
                    frame,
                    children: children.to_vec(),
                },
                self.assumptions,
            )
            .0,
        )
    }
}

impl CallFootprint {
    /// Substitute the selected argument only where it is the exact base.
    /// Looking up an alias of a derived address here would let a one-past
    /// pointer spend bytes of an adjacent literal. Evaluate displaced and
    /// multi-pointer bodies at their resolved arguments instead.
    pub(super) fn at_literal_argument(
        &self,
        arguments: &ResourceFieldValues,
        resolved: &ResourceFieldValues,
    ) -> Option<Vec<ResourceFact>> {
        let mut pointers = arguments.pointers();
        let source = pointers.next()?.address();
        if pointers.next().is_some() {
            return None;
        }
        let literal = resolved.pointers().next()?.address();
        self.written
            .iter()
            .map(|piece| {
                let range = piece.memory_own_range()?;
                (range.base() == source)
                    .then(|| ResourceFact::own_memory(range.with_base(literal.clone())))
            })
            .collect()
    }
}
