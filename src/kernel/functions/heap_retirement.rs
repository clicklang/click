//! Check the resources left behind when a heap block loses its identity.
use super::given_up_folds::composite_definition;
use super::*;

enum Retirement<'a> {
    Direct {
        entry: &'a ExecutionState,
        element_width: u32,
    },
    Call {
        lent: &'a ResourceContext,
        body_of: &'a dyn Fn(&ResourceFact) -> ResourceContext,
        definitions: &'a [CompositeResourceDefinition],
    },
}

/// Free and realloc consume the block directly. Use its stored element width
/// and the facts of the valid composition before consumption.
pub(in crate::kernel) fn heap_retirement_refusal(
    entry: &ExecutionState,
    kept: &ResourceContext,
    base: &Address,
    bytes: &AllocationSize,
    element_width: u32,
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    first_stale_resource(
        kept,
        base,
        bytes,
        assumptions,
        Retirement::Direct {
            entry,
            element_width,
        },
    )
    .map(|resource| RuntimeError::StaleResourceAfterFree {
        resource: Box::new(resource.clone()),
    })
}

/// The resource the caller keeps across a call that could still refer to an
/// allocation the call retires, or `None` when every kept resource is known
/// separate from it.
///
/// `lent` is what the caller handed the callee and `kept` the residual it
/// holds across the call, both expanded under one memory. At the call the two
/// were one valid composition, and owned memory is exclusive: two owned
/// memory facts held at once are disjoint (`MemoryResourceAlgebra`'s
/// `pair_validity_error`, the law `observable_facts_assuming_valid` states
/// for one context). So when an owned memory fact the caller lent covers
/// every byte of the allocation, each owned memory fact the caller kept is
/// disjoint from that allocation by construction and cannot refer to it after
/// the free. A kept view over exactly the bytes of a kept owned memory fact
/// (the view a caller holds of an object it also owns, such as a descriptor
/// whose cells a callee published as read authority) names only those owned
/// bytes, so it is disjoint from the allocation for the same reason. So is a
/// view of bytes the body of a kept, folded owner owns, which
/// `body_of` reads for the one owner that supplies the view, and so is a kept
/// composite that [`is_member_that_views_nothing`]. If that body also holds
/// the allocation of those bytes, the lent owners need not cover the retired
/// one ([`holds_allocation_of`]). That is all the
/// partition speaks for: any other kept view, any other composite, or any
/// kept fact when the lent owners do not cover the whole allocation, still
/// needs a separation the path facts prove (a stated `separate(memory(..),
/// memory(..))` that contains both sides, distinct blocks, disjoint constant
/// intervals, or one context's own composition).
///
/// Only the kept facts that can name the retired block are visited, from the
/// context's indexes, and the lent coverage is decided at most once from the
/// lent facts in that block. A view's owner is found by one exact lookup of
/// the same range owned once, never by a scan, so the work does not grow with
/// unrelated kept resources.
pub(in crate::kernel) fn caller_resource_left_stale_by_retirement<'a>(
    lent: &ResourceContext,
    kept: &'a ResourceContext,
    base: &Address,
    bytes: &AllocationSize,
    body_of: &dyn Fn(&ResourceFact) -> ResourceContext,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Option<&'a ResourceFact> {
    let retirement = Retirement::Call {
        lent,
        body_of,
        definitions,
    };
    first_stale_resource(kept, base, bytes, assumptions, retirement)
}

fn first_stale_resource<'a>(
    kept: &'a ResourceContext,
    base: &Address,
    bytes: &AllocationSize,
    assumptions: &PureFactContext,
    retirement: Retirement<'_>,
) -> Option<&'a ResourceFact> {
    // Most blocks have no remaining dependents. Only project entry facts
    // after the block index has produced a candidate.
    let mut candidates = kept.facts_that_may_refer_to_memory_block(&base.base);
    let first = candidates.next()?;
    let projected;
    let mut retired = None;
    let (assumptions, element_width, lent) = match retirement {
        Retirement::Direct {
            entry,
            element_width,
        } => {
            projected = entry
                .observable_facts_assuming_valid(assumptions)
                .into_iter()
                .fold(assumptions.clone(), |facts, fact| {
                    facts.assume_proposition(fact)
                });
            retired = RetiredBlock::new(entry, kept, base, bytes, element_width, &projected);
            (&projected, element_width, None)
        }
        // Contract separation facts use the default int32 range.
        Retirement::Call {
            lent,
            body_of,
            definitions,
        } => (
            assumptions,
            ProgramType::Int32.byte_width(),
            Some((lent, body_of, definitions)),
        ),
    };
    let mut lent_owners_cover_allocation = None;
    let mut opened_owners = BTreeMap::new();
    for resource in std::iter::once(first).chain(candidates) {
        if let Some((lent, body_of, definitions)) = lent {
            let mut owned_by_the_caller =
                is_member_that_views_nothing(resource, kept, definitions, assumptions)
                    || resource.memory_own_range().is_some()
                        && resource.has_proven_positive_quantity(assumptions);
            if let Some(range) = resource.memory_view_range() {
                crate::instrumentation::record_deterministic_work(1);
                let owned = ResourceFact::own(Resource::Memory(range.clone()));
                if kept.contains_exact_representation(&owned) {
                    owned_by_the_caller = true;
                } else if let Some(owner) = kept.owner_projecting_view(resource)
                    && owner.has_proven_positive_quantity(assumptions)
                {
                    let body = opened_owners
                        .entry(owner.resource())
                        .or_insert_with(|| body_of(owner));
                    if body.directly_supporting_fact(&owned, assumptions).is_some() {
                        if holds_allocation_of(body, range, assumptions) {
                            continue;
                        }
                        owned_by_the_caller = true;
                    }
                }
            }
            if owned_by_the_caller
                && *lent_owners_cover_allocation.get_or_insert_with(|| {
                    lent_owned_memory_covers_allocation(lent, base, bytes, assumptions)
                })
            {
                continue;
            }
        }
        if retired.as_ref().is_some_and(|retired| {
            retired.misses_kept_memory(resource, &mut opened_owners, assumptions)
        }) {
            continue;
        }
        if !resource.is_proven_separate_from_allocation_with_element_width(
            base,
            bytes,
            element_width,
            assumptions,
        ) {
            return Some(resource);
        }
    }
    None
}

/// Whether an owner with this `body` holds the allocation that `range` lies in.
/// No two allocations held at once are one block, so the range is then apart
/// from any other block the partition held, however much of that block was owned.
/// Looks up one allocation, by the start of the object `range` is in.
fn holds_allocation_of(
    body: &ResourceContext,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    let token = ResourceFact::own_allocation(range.base().object_base(), 0u32);
    body.direct_match_candidates_for(&token, assumptions)
        .first()
        .is_some_and(|held| {
            held.has_proven_positive_quantity(assumptions)
                && held.allocation_size().is_some_and(|(base, bytes)| {
                    memory_range_covers(
                        &bytes.byte_range(base.address().clone()),
                        range,
                        assumptions,
                    )
                })
        })
}

/// Whether `resource` is a folded member of the partition whose whole meaning
/// is memory it owns: its definition views nothing, at any depth, and reads
/// what it covers only from its own cells. The memory is then apart from every
/// other member's, whether or not its body's condition is decided.
fn is_member_that_views_nothing(
    resource: &ResourceFact,
    members: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> bool {
    let ResourceFact::Own(Resource::Composite { name, .. }, _) = resource else {
        return false;
    };
    resource_definition(definitions, name).is_some_and(|definition| {
        !definition.has_a_view
            && !definition.nests_a_view
            && !definition.reaches_population
            && !definition.contains_mutex_authority
            && (!definition.footprint_reads_memory || definition.footprint_reads_only_owned_cells)
    }) && resource.has_proven_positive_quantity(assumptions)
        && members.is_independent_member(resource)
}

/// The block a `free` or `realloc` consumed from the partition that also held
/// every kept resource. It was one owned range of that partition, so any other
/// owned member misses it, whatever block its address is spelled in.
struct RetiredBlock {
    block: Resource,
    /// The kept resources without the members a scope holds open. An open
    /// member stays listed beside its own exposed body, and the block may
    /// have been a piece of that body.
    settled: ResourceContext,
    /// The state the block was held in: a containment fact about a resource
    /// whose footprint is read from memory names the state it describes.
    described: StateDescription,
    /// The state itself, which a folded owner's body is read in.
    entry: ExecutionState,
}

impl RetiredBlock {
    fn new(
        entry: &ExecutionState,
        kept: &ResourceContext,
        base: &Address,
        bytes: &AllocationSize,
        element_width: u32,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        let count = bytes.stored_element_count(element_width)?;
        Some(Self {
            block: Resource::Memory(bytes.range_with_stored_count(
                base.clone(),
                count,
                element_width,
            )),
            settled: entry.owners_kept_outside_open_members(kept, assumptions),
            described: entry.description(),
            entry: entry.clone(),
        })
    }

    /// Whether the partition separates kept memory from this block, asked of
    /// the one member that accounts for it: an owned range is its own member,
    /// and a view's member is the owned range it is a view of, or the owner that
    /// supplies it, once that owner is shown to contain the view. A range that path facts place in the block
    /// is not decided here. `false` proves nothing: the caller then asks for
    /// a separation in full.
    fn misses_kept_memory<'a>(
        &'a self,
        resource: &ResourceFact,
        opened_owners: &mut BTreeMap<&'a Resource, ResourceContext>,
        assumptions: &PureFactContext,
    ) -> bool {
        let Self {
            block,
            settled,
            described,
            entry,
        } = self;
        let definitions = entry.resource_definitions.as_deref().unwrap_or_default();
        let Resource::Memory(_) = resource.resource() else {
            return false;
        };
        crate::instrumentation::record_deterministic_work(1);
        if resource.resource().is_string_literal()
            || assumptions.resource_separation_conflicts_with_equalities(block, resource.resource())
        {
            return false;
        }
        if resource.is_own() {
            return settled.is_independent_member(resource)
                && resource.has_proven_positive_quantity(assumptions);
        }
        if assumptions.proves_resource_contains(block, resource.resource()) {
            return false;
        }
        // An open member's own views are of memory its exposed body owns.
        let owned = ResourceFact::own(resource.resource().clone());
        settled.is_independent_member(&owned)
            || settled
                .owner_projecting_view(resource)
                .is_some_and(|owner| {
                    owner.has_proven_positive_quantity(assumptions)
                        && (projects_only_what_it_owns(owner, definitions)
                            || std::iter::once(owner.resource().clone())
                                .chain(owner.resource().descriptions_in(described))
                                .any(|owner| {
                                    assumptions
                                        .proves_resource_contains(&owner, resource.resource())
                                })
                            || opened_owners
                                .entry(owner.resource())
                                .or_insert_with(|| {
                                    let body =
                                        held_owner_memory(owner, definitions, entry, assumptions);
                                    ResourceContext::new_with_equalities(assumptions)
                                        .unchecked_with_facts(body)
                                })
                                .directly_supporting_fact(&owned, assumptions)
                                .is_some())
                })
    }
}

/// Whether every view projected from `owner` is of memory it owns, where no
/// containment fact can say so because the owner hides a pointer.
fn projects_only_what_it_owns(
    owner: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    let name = match owner.resource() {
        Resource::Composite { name, .. } => name.as_str(),
        Resource::Instance(instance) => instance.name(),
        _ => return false,
    };
    composite_definition(definitions, name)
        .is_some_and(|definition| definition.hides_pointer && definition.held_footprint_is_fixed)
}

/// Whether `lent` owns the allocation's whole byte range `base[0..bytes]`, in
/// one memory fact or in adjacent ones. Coverage is the ordinary proof-aware
/// `memory_range_covers`, so the owner may spell the range in another element
/// width or with provably equal endpoints. Adjacent facts are joined as a plain
/// `free` joins them: from the base, one lookup per fact, up to the first gap.
/// A size written `n * w` is asked for as `n` elements first, as `free` asks for
/// it: that is how an owner of a variable-size array spells its range.
pub(super) fn lent_owned_memory_covers_allocation(
    lent: &ResourceContext,
    base: &Address,
    bytes: &AllocationSize,
    assumptions: &PureFactContext,
) -> bool {
    let owned = ResourceFact::own_memory(bytes.byte_range(base.clone()));
    let in_one_fact = match bytes
        .int32_byte_operand()
        .and_then(MachineOperandView::word32_constant)
    {
        Some(constant) if constant > 0 => lent.owns_storage_access(base, constant, assumptions),
        _ => lent.directly_supporting_fact(&owned, assumptions).is_some(),
    };
    in_one_fact
        || bytes
            .written_element_range(base.clone())
            .is_some_and(|elements| {
                lent.satisfies_fact(&ResourceFact::own_memory(elements), assumptions)
            })
        || lent.satisfies_fact(&owned, assumptions)
}
