//! Selected source queries; enumeration carries exact premises, not new authority.
use super::*;
use crate::kernel::MachineIntegerType;
use crate::kernel::Proposition;
use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey;
use crate::kernel::assumptions::load_state_and_pointer;
use crate::kernel::assumptions::{parameter_alias_bucket, parameter_partition_variable};
use crate::kernel::reasoning::memories_match_for_pointer_load;
use std::collections::BTreeSet;

impl EqualityGraph {
    pub(in crate::kernel) fn offsets_with_an_alias_at_root(
        &self,
        root: &Option<AddressOffset>,
    ) -> Vec<AddressOffset> {
        self.admitted
            .pointer_offset_aliases_by_root
            .get(root)
            .into_iter()
            .flat_map(|pairs| pairs.iter())
            .map(|(aliased, _)| {
                crate::instrumentation::record_deterministic_work(1);
                aliased.clone()
            })
            .collect()
    }

    pub(in crate::kernel) fn has_address_base_aliases(&self) -> bool {
        !self.admitted.address_base_aliases.is_empty()
    }

    pub(in crate::kernel) fn exact_pointer_offset_aliases(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = Address> + '_ {
        let block = pointer.base.clone();
        self.admitted
            .pointer_offset_aliases
            .get(&pointer.offset)
            .into_iter()
            .flat_map(|aliases| aliases.iter())
            .map(move |offset| Address::new(block.clone(), offset.clone()))
    }

    pub(in crate::kernel) fn exact_pointer_offset_alias_count(&self, pointer: &Address) -> usize {
        self.admitted
            .pointer_offset_aliases
            .get(&pointer.offset)
            .map_or(0, |aliases| aliases.len())
    }

    pub(in crate::kernel) fn exactly_aliased_pointers(
        &self,
    ) -> impl ExactSizeIterator<Item = &Address> {
        self.admitted.address_base_aliases.keys()
    }

    /// A unique directly stated alias, selected by cached bucket length.
    /// Multiple alternatives belong to premise search, not checked lookup.
    pub(in crate::kernel) fn unique_exact_pointer_alias(
        &self,
        pointer: &Address,
    ) -> Option<&Address> {
        let aliases = self.admitted.address_base_aliases.get(pointer)?;
        if aliases.len() != 1 {
            return None;
        }
        aliases.iter().next().map(|(alias, _)| alias)
    }

    /// The true condition stating a direct alias.
    pub(in crate::kernel) fn exact_alias_source(
        &self,
        pointer: &Address,
        alias: &Address,
    ) -> Option<&StoredConditionTerm> {
        self.admitted.address_base_aliases.get(pointer)?.get(alias)
    }

    /// The one string-literal address `pointer` is stated equal to, by a
    /// keyed get and the bucket's cached length: none when it is stated equal
    /// to no literal, or to two different ones.
    pub(in crate::kernel) fn unique_string_literal_alias(
        &self,
        pointer: &Address,
    ) -> Option<&Address> {
        let literals = self.admitted.string_literal_aliases.get(pointer)?;
        if literals.len() != 1 {
            return None;
        }
        literals.iter().next().map(|(literal, _)| literal)
    }

    /// Address order puts `p` itself away from the run of `p + c`, so it is
    /// looked up apart.
    pub(in crate::kernel) fn aliased_pointers_on_line_of(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = &Address> {
        let aliases = &self.admitted.address_base_aliases;
        let (stem, _) = crate::kernel::primitives::offset_stem_and_constant(&pointer.offset);
        let place = |displacement: i64| {
            let displacement = AddressOffset::constant(displacement);
            pointer.with_offset(match stem {
                Some(stem) => AddressOffset::add(stem.clone(), displacement),
                None => displacement,
            })
        };
        let itself = stem.and_then(|_| aliases.get_key_value(&place(0)));
        let (first, last) = (place(i64::MIN), place(i64::MAX));
        std::iter::successors(aliases.get_greater_than(&first), |(pointer, _)| {
            aliases.get_greater_than(pointer)
        })
        .take_while(move |(pointer, _)| **pointer <= last)
        .chain(itself)
        .map(|(pointer, _)| pointer)
        .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    pub(in crate::kernel) fn exact_pointer_aliases(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = &Address> {
        self.admitted
            .address_base_aliases
            .get(pointer)
            .into_iter()
            .flat_map(|aliases| aliases.iter().map(|(alias, _)| alias))
    }

    pub(in crate::kernel) fn exact_uint64_equalities(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> impl Iterator<Item = (MachineOperandView<'_>, &Proposition)> {
        self.wide_citations_for_key(&ScalarOperandKey::for_format(
            MachineIntegerType::UInt64,
            term,
        ))
    }

    fn wide_citations_for_key<'a>(
        &'a self,
        key: &ScalarOperandKey,
    ) -> impl Iterator<Item = (MachineOperandView<'a>, &'a Proposition)> + use<'a> {
        self.admitted
            .bitvector64_equality_facts
            .get(key)
            .into_iter()
            .flat_map(super::admitted::WideCitations::neighbors)
    }

    /// Shared Integer observations also admit normalized equalities, including
    /// comparisons expressed at the mathematical Integer sort.
    pub(super) fn wide_constant_neighbors(
        &self,
        term: MachineOperandView<'_>,
    ) -> impl Iterator<Item = (MachineOperandView<'_>, &Proposition)> {
        let key = ScalarOperandKey::for_format(MachineIntegerType::UInt64, term);
        let normalized = matches!(term, MachineOperandView::Shared(_)).then(|| {
            self.admitted
                .wide_constant_sources
                .normalized_neighbors(&key)
        });
        self.wide_citations_for_key(&key)
            .chain(normalized.into_iter().flatten())
    }

    pub(in crate::kernel) fn algebraic_constructor_field_sources(
        &self,
        field: &Proposition,
    ) -> impl Iterator<Item = &(Proposition, usize)> {
        self.admitted
            .algebraic_constructor_field_equalities
            .get(field)
            .into_iter()
            .flat_map(|sources| sources.iter().map(|(source, ())| source))
    }
}

impl EqualityGraph {
    #[cfg(test)]
    pub(in crate::kernel) fn recorded_uint64_equals(
        &self,
        term: MachineOperandView<'_>,
    ) -> Vec<(MachineOperandView<'_>, &Proposition)> {
        let exact: Vec<_> = self.exact_uint64_equalities(term).collect();
        if !exact.is_empty() {
            return exact;
        }
        self.transported_uint64_equals(term)
    }

    /// [`Self::recorded_uint64_equals`], keeping of the exact equals only
    /// those that mention a pointer address, from their admission index.
    /// The load transport applies, as there, when the word has no exact equal.
    pub(in crate::kernel) fn recorded_uint64_address_equals(
        &self,
        term: MachineOperandView<'_>,
    ) -> Vec<(MachineOperandView<'_>, &Proposition)> {
        let key = ScalarOperandKey::for_format(MachineIntegerType::UInt64, term);
        if self.admitted.bitvector64_equality_facts.contains_key(&key) {
            return self
                .admitted
                .wide_address_citations
                .get(&key)
                .into_iter()
                .flat_map(super::admitted::WideCitations::neighbors)
                .collect();
        }
        self.transported_uint64_equals(term)
    }

    fn transported_uint64_equals(
        &self,
        term: MachineOperandView<'_>,
    ) -> Vec<(MachineOperandView<'_>, &Proposition)> {
        let Some((query_memory, pointer, kind)) = load_state_and_pointer(term) else {
            return Vec::new();
        };
        let mut transported = Vec::new();
        let candidates = self
            .admitted
            .wide_load_sources
            .get(&(pointer.clone(), kind));
        for (_, citation) in candidates.into_iter().flat_map(|sources| sources.iter()) {
            crate::instrumentation::record_deterministic_work(1);
            let [side, other] = citation.operands();
            if let Some((fact_memory, _, _)) = load_state_and_pointer(side)
                && memories_match_for_pointer_load(&fact_memory, &query_memory, &pointer)
            {
                transported.push((other, citation.source.as_ref()));
            }
        }
        transported
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn exact_literal_sources<'a>(
        &self,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Option<&crate::persistent::PersistentMap<crate::kernel::StoredConditionTerm, i64>> {
        self.admitted.exact_constant_equalities.get(
            &crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey::new(term.into()),
        )
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn has_parameter_store_alias_sources(&self, pointer: &Address) -> bool {
        let bucket = parameter_alias_bucket(pointer);
        self.admitted
            .wide_pointer_alias_endpoints_by_object
            .contains_key(&bucket)
            || self
                .admitted
                .pointer_alias_endpoints_by_object
                .contains_key(&bucket)
            || parameter_partition_variable(&bucket).is_some_and(|variable| {
                self.exact_uint64_equalities(MachineOperandView::Shared(&KernelTerm::variable(
                    KernelType::Program(ProgramType::UInt64),
                    variable,
                )))
                .next()
                .is_some()
            })
    }

    pub(in crate::kernel) fn parameter_store_numeric_connectivity(
        &self,
        base: Option<&Address>,
    ) -> Option<&super::NumericAddressConnectivity> {
        // A write can use the numeric projection unless its own component
        // can reach an exact pointer edge or a raw coordinate equality.
        // Cache warm-up names no write.
        let connectivity = &self.admitted.numeric_address_connectivity;
        base.is_none_or(|base| {
            !connectivity.reaches_raw_store_coordinate(base)
                && (self.admitted.address_base_aliases.is_empty()
                    || (!self
                        .admitted
                        .pointer_alias_endpoints_by_object
                        .contains_key(base)
                        && !connectivity.reaches_pointer_alias(base)))
        })
        .then_some(connectivity)
    }

    pub(in crate::kernel) fn parameter_store_alias_bases(
        &self,
        base: &Address,
    ) -> Option<BTreeSet<Address>> {
        let mut bases = BTreeSet::new();
        self.visit_alias_objects(vec![base.clone()], |pointer| {
            if let Some(variable) = parameter_partition_variable(pointer) {
                if self.admitted.bitvector64_equality_facts.contains_key(
                    &crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey::for_format(
                        MachineIntegerType::UInt64,
                        crate::kernel::MachineOperandView::Shared(&KernelTerm::variable(
                            KernelType::Program(ProgramType::UInt64),
                            variable,
                        )),
                    ),
                ) {
                    return None;
                }
                bases.insert(pointer.clone());
            }
            Some(())
        })?;
        Some(bases)
    }

    /// Visits once each object that a chain of pointer or numeric address
    /// equalities joins to one of the `pending` addresses, theirs included,
    /// until `visit` returns `None`. The work is the equalities on those chains.
    pub(in crate::kernel) fn visit_alias_objects(
        &self,
        mut pending: Vec<Address>,
        mut visit: impl FnMut(&Address) -> Option<()>,
    ) -> Option<()> {
        let mut seen = BTreeSet::new();
        let mut visited_terms = BTreeSet::new();
        while let Some(pointer) = pending.pop() {
            let pointer = parameter_alias_bucket(&pointer);
            if !seen.insert(pointer.clone()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            visit(&pointer)?;
            let mut terms: Vec<_> = self
                .admitted
                .wide_pointer_alias_endpoints_by_object
                .get(&pointer)
                .into_iter()
                .flat_map(|endpoints| {
                    endpoints
                        .iter()
                        .map(|(key, address)| (key.clone(), Some(address.clone())))
                })
                .collect();
            while let Some((key, address)) = terms.pop() {
                if let Some(address) = address {
                    pending.push(address);
                }
                if !visited_terms.insert(key.clone()) {
                    continue;
                }
                crate::instrumentation::record_deterministic_work(1);
                if let Some(neighbors) = self.admitted.bitvector64_equality_facts.get(&key) {
                    terms.extend(neighbors.iter().map(|(key, citation)| {
                        (
                            key.clone(),
                            citation
                                .neighbor()
                                .integer_address()
                                .and_then(|address| address.export().ok()),
                        )
                    }));
                }
            }
            if let Some(endpoints) = self
                .admitted
                .pointer_alias_endpoints_by_object
                .get(&pointer)
            {
                for endpoint in endpoints.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    if let Some(aliases) = self.admitted.address_base_aliases.get(endpoint) {
                        pending.extend(aliases.keys().cloned());
                    }
                }
            }
        }
        Some(())
    }

    pub(in crate::kernel) fn addresses_numerically_connected(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        self.admitted
            .numeric_address_connectivity
            .connected(left, right)
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn reset_closure(&mut self) {
        let sources = {
            let state = self.state.lock().expect("equality graph");
            (
                state.pointer_fact_inputs.clone(),
                state.condition_pointer_fact_inputs.clone(),
            )
        };
        let admitted = std::mem::take(&mut self.admitted);
        *self = Self::default();
        self.admitted = admitted;
        for (_, source) in sources.0.iter().chain(sources.1.iter()) {
            self.adjust_pointer_fact_source(source, true);
        }
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn identity_only(&self) -> Self {
        let mut identity = Self::default();
        identity.admitted.typed_pointer_read_definitions =
            self.admitted.typed_pointer_read_definitions.clone();
        identity
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn has_wide_pointer_sources(&self) -> bool {
        !self
            .admitted
            .wide_pointer_alias_endpoints_by_object
            .is_empty()
    }
}
