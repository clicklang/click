//! Exact, persistent admission inputs owned by the equality service.
//! These indexes retain source spellings and premises for certificate
//! selection. They are not independent equality decisions.
use crate::kernel::MachineOperandView;
use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey;
use crate::kernel::primitives::*;
use crate::persistent::PersistentMap;

/// Equal numeric neighbors may come from different declarations or read points.
/// Each admission keeps its oriented premise, including both sides of an
/// equality whose endpoints share the same numeric key.
#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct WideCitations(PersistentMap<(ScalarOperandKey, usize), WideCitation>);

#[derive(Clone, Debug)]
pub(in crate::kernel) struct WideCitation {
    operands: [StoredMachineTerm; 2],
    pub(super) source: std::sync::Arc<Proposition>,
}

impl WideCitation {
    pub(super) fn directions(
        operands: [MachineOperandView<'_>; 2],
        source: &Proposition,
    ) -> [Self; 2] {
        let [left, right] = operands
            .map(|operand| StoredMachineTerm::from_operand(operand).expect("machine operand"));
        let source = std::sync::Arc::new(source.clone());
        [
            Self {
                operands: [left.clone(), right.clone()],
                source: source.clone(),
            },
            Self {
                operands: [right, left],
                source,
            },
        ]
    }

    pub(super) fn neighbor(&self) -> MachineOperandView<'_> {
        self.operands[1].operand_view()
    }

    pub(super) fn operands(&self) -> [MachineOperandView<'_>; 2] {
        self.operands
            .each_ref()
            .map(StoredMachineTerm::operand_view)
    }
}

impl WideCitations {
    pub(super) fn insert(&mut self, neighbor: &ScalarOperandKey, citation: WideCitation) {
        self.0.insert((neighbor.clone(), self.0.len()), citation);
    }

    pub(super) fn neighbors(&self) -> impl Iterator<Item = (MachineOperandView<'_>, &Proposition)> {
        self.0
            .values()
            .map(|citation| (citation.neighbor(), citation.source.as_ref()))
    }

    /// The neighbors that `earlier`, which this grew from, lacks.
    pub(in crate::kernel) fn neighbors_since<'a>(
        &'a self,
        earlier: &'a Self,
    ) -> impl Iterator<Item = MachineOperandView<'a>> {
        earlier
            .0
            .changed_entries(&self.0)
            .filter_map(|(_, _, citation)| Some(citation?.neighbor()))
    }

    pub(in crate::kernel) fn iter(
        &self,
    ) -> impl Iterator<Item = (&ScalarOperandKey, &WideCitation)> {
        self.0.iter().map(|((key, _), citation)| (key, citation))
    }
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct InputData {
    pub(in crate::kernel) wide_constant_sources: super::wide_sources::WideEqualitySources,
    pub(in crate::kernel) numeric_address_connectivity:
        super::wide_sources::NumericAddressConnectivity,
    /// Value-level pointer origins. C address comparisons never enter this graph.
    pub(in crate::kernel) pointer_address_sources: crate::persistent::PersistentMap<
        StoredConditionTerm,
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >,
    pub(in crate::kernel) provenance_graph:
        crate::kernel::pointer_provenance::ValueClasses<Address>,
    pub(in crate::kernel) bounds_graph: crate::kernel::pointer_provenance::ValueClasses<Address>,
    /// The allocations (provenance roots) that a stated `same_allocation`
    /// names, and the representatives of their classes in `provenance_graph`.
    /// A pointer with one of these provenances is not null: null has no
    /// provenance (`design/pointer-model.md`).
    pub(in crate::kernel) nonnull_allocations: crate::persistent::PersistentSet<Address>,
    pub(in crate::kernel) pointer_value_classes:
        crate::kernel::pointer_provenance::ValueClasses<Pointer>,
    pub(in crate::kernel) pointer_equalities: crate::persistent::PersistentSet<(Pointer, Pointer)>,

    /// Conservative source-dependency selectors for parameter-store shortcuts.
    /// These record syntax, not equality classes or permission authority.
    pub(in crate::kernel) scalar_dependencies: crate::persistent::PersistentSet<Variable>,
    /// Full-width load premises by exact address and interpretation. MemoryState
    /// transport checks only this bucket; it never scans ambient conditions.
    pub(in crate::kernel) wide_load_sources:
        crate::persistent::PersistentMap<(Address, LoadKind), WideCitations>,
    /// True 64-bit equalities as an undirected adjacency map, derived
    /// incrementally from `condition_facts`. Unchanged branches share it;
    /// inserting an equality updates only its two endpoints.
    pub(in crate::kernel) bitvector64_equality_facts: crate::persistent::PersistentMap<
        crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey,
        WideCitations,
    >,
    /// The part of `bitvector64_equality_facts` whose neighbor mentions a
    /// pointer address (`word == address(p) + tag`), keyed by the other
    /// side. A tagged-address search reads only these, so a word equal to
    /// many plain values, such as a constant, does not visit them.
    pub(in crate::kernel) wide_address_citations: crate::persistent::PersistentMap<
        crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey,
        WideCitations,
    >,
    /// Exact literal-pinning source premises, in deterministic source order.
    pub(in crate::kernel) exact_constant_equalities: crate::persistent::PersistentMap<
        crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey,
        crate::persistent::PersistentMap<crate::kernel::StoredConditionTerm, i64>,
    >,
    /// Exact alignment premises, including their numeric address annotations.
    pub(in crate::kernel) pointer_alignment_facts: crate::persistent::PersistentMap<
        (Address, u64),
        crate::persistent::PersistentSet<crate::kernel::StoredConditionTerm>,
    >,
    /// Exact equalities between two pointers of *different* blocks, indexed
    /// under each side and carrying the fact that states them. An equality
    /// inside one block is an `AddressOffsetEqual` that never reaches this
    /// index (`StoredConditionTerm::address_equal`), so an entry here always says
    /// that two block spellings name one address. Derived incrementally from
    /// `condition_facts`, like every other index above, so asking what one
    /// pointer is proved equal to is a keyed lookup rather than a scan of
    /// every pointer comparison the path happens to hold.
    pub(in crate::kernel) local_pointer_aliases:
        crate::persistent::PersistentSet<StoredConditionTerm>,
    pub(in crate::kernel) address_base_aliases: crate::persistent::PersistentMap<
        Address,
        crate::persistent::PersistentMap<Address, StoredConditionTerm>,
    >,
    /// The string-literal entries of `address_base_aliases`, under the
    /// pointer they alias: maintained beside it, so the literal a pointer is
    /// stated equal to is one keyed get and a cached length, however many
    /// other pointers it is stated equal to. One entry names the literal;
    /// two name different literals, and so none.
    pub(in crate::kernel) string_literal_aliases: crate::persistent::PersistentMap<
        Address,
        crate::persistent::PersistentMap<Address, StoredConditionTerm>,
    >,
    /// Cross-block alias endpoints grouped by object. External arguments
    /// use their offset stem, since all parameters share one block; other
    /// blocks use one bucket. Derived incrementally from exact aliases.
    pub(in crate::kernel) pointer_alias_endpoints_by_object:
        crate::persistent::PersistentMap<Address, crate::persistent::PersistentSet<Address>>,
    /// Pointer-address endpoints of full-width equalities, by object.
    /// Lets store framing follow address copies without scanning size facts.
    pub(in crate::kernel) wide_pointer_alias_endpoints_by_object: crate::persistent::PersistentMap<
        Address,
        crate::persistent::PersistentSet<(ScalarOperandKey, Address)>,
    >,
    pub(in crate::kernel) algebraic_graph_equalities: crate::persistent::PersistentMap<
        (
            crate::kernel::SharedPureApplication,
            crate::kernel::SharedPureApplication,
        ),
        (),
    >,
    /// Exact defining equations for pointer-typed reads issued on this path,
    /// indexed by their load variable. Producer metadata certifies the C
    /// value's type; the equation supplies its state and address. Both
    /// are required before a graph query may use the read as a bridge.
    pub(in crate::kernel) typed_pointer_read_definitions: crate::persistent::PersistentMap<
        Variable,
        crate::persistent::PersistentMap<((u32, u32), Address), (Address, ProgramPoint)>,
    >,
    /// Normalized same-block pointer equalities, indexed under each offset.
    pub(in crate::kernel) pointer_offset_aliases: crate::persistent::PersistentMap<
        AddressOffset,
        crate::persistent::PersistentSet<AddressOffset>,
    >,
    /// `pointer_offset_aliases` again, keyed by the alias offset's root atom
    /// (`resource_algebra::offset_root_atom`).
    pub(in crate::kernel) pointer_offset_aliases_by_root: crate::persistent::PersistentMap<
        Option<AddressOffset>,
        crate::persistent::PersistentSet<(AddressOffset, AddressOffset)>,
    >,
    /// Admission-time keys of the admitted scalar evidence inputs.
    pub(in crate::kernel) scalar_evidence_keys: crate::persistent::PersistentMap<
        crate::kernel::StoredConditionTerm,
        (SharedMachineIntegerTerm, SharedMachineIntegerTerm),
    >,
    /// Direct written scalar-to-literal equalities, independent of native vs
    /// shared comparison spelling.
    pub(in crate::kernel) scalar_literal_inputs:
        crate::persistent::PersistentSet<(SharedMachineIntegerTerm, u32)>,
    /// Canonical source endpoints and their exact admitted premises. Used only
    /// for evidence enumeration and paths, never as a second equality decision.
    pub(in crate::kernel) scalar_evidence_inputs: crate::persistent::PersistentMap<
        SharedMachineIntegerTerm,
        crate::persistent::PersistentMap<
            SharedMachineIntegerTerm,
            crate::persistent::PersistentMap<crate::kernel::StoredConditionTerm, Proposition>,
        >,
    >,
    /// Exact equalities between two applications of one algebraic
    /// constructor, indexed by each field equality they entail. Both levels
    /// are persistent so adding one proof fact changes logarithmically many
    /// nodes instead of cloning an ambient fact table.
    pub(in crate::kernel) algebraic_constructor_field_equalities: crate::persistent::PersistentMap<
        Proposition,
        crate::persistent::PersistentMap<(Proposition, usize), ()>,
    >,
}

impl InputData {
    /// `mentions_address[side]` says whether `operands[side]` mentions a
    /// pointer address.
    pub(in crate::kernel) fn file_wide_citations(
        &mut self,
        operands: [MachineOperandView<'_>; 2],
        source: &Proposition,
        mentions_address: [bool; 2],
    ) {
        let keys = operands
            .map(|operand| ScalarOperandKey::for_format(MachineIntegerType::UInt64, operand));
        let addresses = operands.map(|operand| operand.integer_address()?.export().ok());
        let pointer_alias_endpoints = &self.pointer_alias_endpoints_by_object;
        self.numeric_address_connectivity.record(
            [
                (&keys[0], addresses[0].as_ref()),
                (&keys[1], addresses[1].as_ref()),
            ],
            |bucket| pointer_alias_endpoints.contains_key(bucket),
        );
        let citations = WideCitation::directions(operands, source);
        for (side, (address, citation)) in addresses.into_iter().zip(citations).enumerate() {
            let key = &keys[side];
            let mut neighbors = self
                .bitvector64_equality_facts
                .get(key)
                .cloned()
                .unwrap_or_default();
            let other_side = 1 - side;
            let neighbor = &keys[other_side];
            if let Some((_, pointer, kind)) =
                crate::kernel::assumptions::load_state_and_pointer(operands[side])
            {
                let cell = (pointer, kind);
                let mut citations = self
                    .wide_load_sources
                    .get(&cell)
                    .cloned()
                    .unwrap_or_default();
                citations.insert(neighbor, citation.clone());
                self.wide_load_sources.insert(cell, citations);
            }
            if mentions_address[other_side] {
                let mut addresses = self
                    .wide_address_citations
                    .get(key)
                    .cloned()
                    .unwrap_or_default();
                addresses.insert(neighbor, citation.clone());
                self.wide_address_citations.insert(key.clone(), addresses);
            }
            neighbors.insert(neighbor, citation);
            self.bitvector64_equality_facts
                .insert(key.clone(), neighbors);
            if let Some(address) = address {
                let bucket = crate::kernel::assumptions::parameter_alias_bucket(&address);
                let endpoints = self
                    .wide_pointer_alias_endpoints_by_object
                    .get(&bucket)
                    .cloned()
                    .unwrap_or_default();
                self.wide_pointer_alias_endpoints_by_object
                    .insert(bucket, endpoints.with_value((key.clone(), address)));
            }
        }
    }
}

/// Source premises may themselves carry memory/proof contexts. Erasing only
/// this owning allocation breaks the recursive Send/Sync type path through
/// resource indexes that retain a graph. Access stays typed inside the service;
/// clones share this allocation until their first source mutation.
#[derive(Clone)]
pub(in crate::kernel) struct AdmittedInputs(std::sync::Arc<dyn std::any::Any + Send + Sync>);

impl Default for AdmittedInputs {
    fn default() -> Self {
        Self(std::sync::Arc::new(InputData::default()))
    }
}
impl std::fmt::Debug for AdmittedInputs {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AdmittedInputs").finish_non_exhaustive()
    }
}
impl std::ops::Deref for AdmittedInputs {
    type Target = InputData;
    fn deref(&self) -> &InputData {
        self.0
            .downcast_ref()
            .expect("equality service input allocation")
    }
}
impl std::ops::DerefMut for AdmittedInputs {
    fn deref_mut(&mut self) -> &mut InputData {
        if std::sync::Arc::get_mut(&mut self.0).is_none() {
            self.0 = std::sync::Arc::new((**self).clone());
        }
        std::sync::Arc::get_mut(&mut self.0)
            .expect("unique input allocation")
            .downcast_mut()
            .expect("equality service input allocation")
    }
}
