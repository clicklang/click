//! Shared pointer-class lookup for predicates, callback witnesses and checked object types.
//! Exact source handles are payloads, never class keys or inferred premises.
use super::*;

impl EqualityGraph {
    #[cfg(test)]
    pub(in crate::kernel) fn take_pointer_fact_merge_visits() -> usize {
        terms::take_pointer_fact_merge_visits()
    }

    /// Checked values retained directly by an admitted, unconditional atom.
    /// Opaque call arguments may carry annotations from another interning
    /// context; they are not evidence here. Binders and states stay opaque.
    fn object_type_keys(proposition: &Proposition) -> BTreeSet<(Address, terms::PointerFactKey)> {
        use crate::kernel::KernelTerm;
        use crate::kernel::primitives::structure::Head;
        enum Work<'a> {
            Root(&'a KernelTerm),
            Term(&'a Term),
            Model(&'a AlgebraicTerm),
            Value(&'a ProgramValue),
            Pointer(&'a Pointer),
        }
        let pointers;
        let mut pending = match proposition {
            Proposition::Equal(a, b) => vec![Work::Term(a), Work::Term(b)],
            Proposition::Predicate { arguments, .. } => arguments.iter().map(Work::Term).collect(),
            Proposition::ConditionIs(field, true)
                if let Some([a, b]) = field.operand_view().algebraic_equality_operands() =>
            {
                vec![Work::Root(a), Work::Root(b)]
            }
            Proposition::ConditionIs(condition, true)
                if let Some(pair) = condition.producer_view().written_pointer_values() =>
            {
                pointers = pair;
                pointers.iter().map(Work::Pointer).collect()
            }
            _ => return BTreeSet::new(),
        };
        let mut keys = BTreeSet::new();
        let mut seen = std::collections::HashSet::new();
        while let Some(work) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match work {
                Work::Term(Term::ProgramValue(value)) => pending.push(match value.root() {
                    Some(root) => Work::Root(root),
                    None => Work::Value(value.old_form()),
                }),
                Work::Term(Term::Algebraic(model)) => pending.push(match model.root() {
                    Some(root) => Work::Root(root),
                    None => Work::Model(model.old_form()),
                }),
                Work::Root(root) => {
                    if !seen.insert(root.id()) {
                        continue;
                    }
                    let layer = root.node().layer();
                    if let Head::Constructor(_) = layer.head {
                        pending.extend(layer.slots().map(|slot| Work::Root(slot.value)));
                    } else if let Some(pointer) = root.pointer_payload() {
                        // Only checked evidence on the complete value is
                        // available here. A declared type alone proves nothing.
                        let node = pointer.node();
                        if let Some(evidence) = node
                            .qualifiers
                            .as_ref()
                            .and_then(|q| q.object_type_evidence.as_ref())
                            .filter(|e| e.checked)
                            && let Ok(address) = node.address.written()
                        {
                            keys.insert((
                                address.clone(),
                                terms::PointerFactKey::ObjectType(evidence.class.clone()),
                            ));
                        }
                    } else if let Some(value) = root.written_program_argument() {
                        pending.push(Work::Value(value));
                    }
                }
                Work::Model(AlgebraicTerm {
                    node: AlgebraicTermNode::Constructor { fields, .. },
                    ..
                }) => {
                    for field in fields {
                        match field {
                            AlgebraicValue::Program(value) => pending.push(Work::Value(value)),
                            AlgebraicValue::Algebraic(model) => pending.push(Work::Model(model)),
                            AlgebraicValue::Integer(_) => {}
                        }
                    }
                }
                Work::Value(ProgramValue::Pointer(pointer)) => pending.push(Work::Pointer(pointer)),
                Work::Pointer(pointer) => {
                    if let Some(evidence) = pointer.object_type_evidence() {
                        keys.insert((
                            pointer.address().clone(),
                            terms::PointerFactKey::ObjectType(evidence.class.clone()),
                        ));
                    }
                }
                _ => {}
            }
        }
        keys
    }

    pub(in crate::kernel) fn has_object_type(
        &self,
        pointer: &Address,
        class: &crate::kernel::effective_type::CAccessClass,
    ) -> bool {
        self.pointer_fact_candidates(pointer, &terms::PointerFactKey::ObjectType(class.clone()))
            .get(&String::new())
            .is_some_and(|sources| !sources.is_empty())
    }

    fn pointer_predicate_key(
        proposition: &crate::kernel::Proposition,
    ) -> Option<(Address, terms::PointerFactKey)> {
        use crate::kernel::Proposition;
        let Proposition::Predicate { name, arguments } = proposition else {
            return None;
        };
        let (position, pointer) = arguments
            .iter()
            .enumerate()
            .find_map(|(position, argument)| Some((position, argument.pointer_value()?)))?;
        // Every coverage fact of one opaque bounds owner shares a bucket, whatever
        // its element width, so a lookup by bounds finds them all.
        if let Some(prefix) = [
            crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX,
            crate::kernel::BLOCK_COVERS_PREDICATE_PREFIX,
        ]
        .into_iter()
        .find(|prefix| name.starts_with(prefix))
        {
            return Some((
                pointer.address().clone(),
                terms::PointerFactKey::PredicateShape(
                    prefix.to_string(),
                    arguments.len(),
                    position,
                    pointer.program_type(),
                ),
            ));
        }
        let key = crate::kernel::proof::fact_keys::pointer_predicate_selector(proposition)
            .map(terms::PointerFactKey::Predicate)
            .unwrap_or_else(|| {
                terms::PointerFactKey::PredicateShape(
                    name.clone(),
                    arguments.len(),
                    position,
                    pointer.program_type(),
                )
            });
        Some((pointer.address().clone(), key))
    }

    /// Retain an exact source proposition in the selected pointer's checked
    /// class. This adds no equality, read permission, or state transport.
    pub(in crate::kernel) fn admit_pointer_fact(
        &self,
        source: &std::sync::Arc<crate::kernel::ExecutionPureFact>,
    ) {
        let source = &(source.clone() as std::sync::Arc<dyn terms::PointerFactSource>);
        use crate::kernel::{FunctionContract, Proposition, Term};
        let proposition = source.proposition();
        if self.admit_address_separation_source(source)
            || self.admit_pointer_distance_source(source)
        {
            return;
        }
        let register = |(pointer, key)| (self.register_address(&pointer), key);
        let keys = Self::object_type_keys(proposition)
            .into_iter()
            .map(register)
            .collect::<Vec<_>>();
        let predicate = Self::pointer_predicate_key(proposition).map(register);
        if keys.is_empty() && predicate.is_none() {
            return;
        }
        let coverage = Self::coverage_extents(proposition);
        let mut state = self.state.lock().expect("equality graph");
        let condition = matches!(proposition, Proposition::ConditionIs(..));
        let inputs = if condition {
            &mut state.condition_pointer_fact_inputs
        } else {
            &mut state.pointer_fact_inputs
        };
        let order = (condition, inputs.insert(source));
        let predicate_address = predicate.as_ref().map(|(address, _)| *address);
        for (address, key) in keys.into_iter().chain(predicate) {
            state
                .terms
                .admit_pointer_fact(address.0, key, order, source);
        }
        // A coverage fact's predicate key names its bounds owner.
        for (filing, (origin, start, end)) in coverage.iter().enumerate() {
            let owner = predicate_address.expect("coverage bounds owner");
            state.admit_coverage_range(
                Self::coverage_kind(proposition).expect("a coverage fact has a kind"),
                (origin, owner),
                [start, end],
                2 * order.1 + filing,
                source,
            );
        }
        // A contract fact names its function value first; the values after
        // it fix the contract's value parameters.
        if let Proposition::Predicate { name, arguments } = proposition
            && FunctionContract::surface_name_from_predicate(name).is_some()
            && matches!(&(
                arguments.as_slice()), [Term::ExecutionState(_), term_source_0 @ Term::ProgramValue(_), values @ ..] if term_source_0.pointer_value().is_some() && values.iter().all(|value| matches!(value, Term::ProgramValue(_))))
        {
            state.terms.admit_pointer_fact(
                predicate_address.expect("contract pointer").0,
                terms::PointerFactKey::FunctionContracts,
                order,
                source,
            );
        }
    }

    fn pointer_fact_candidates(
        &self,
        pointer: &Address,
        key: &terms::PointerFactKey,
    ) -> terms::PointerFactBucket {
        let address = self.register_address(pointer);
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .pointer_facts(address.0, key)
    }

    pub(in crate::kernel) fn knows_pointer_predicate(
        &self,
        proposition: &crate::kernel::Proposition,
    ) -> bool {
        use crate::kernel::{Proposition, Term};
        // A claim on a block is found by place (`block_coverage_facts`), not
        // among every claim on it.
        if Self::coverage_kind(proposition) == Some(terms::CoverageKind::BlockPosition) {
            return false;
        }
        let Some((pointer, key)) = Self::pointer_predicate_key(proposition) else {
            return false;
        };
        let Proposition::Predicate { name, arguments } = proposition else {
            return false;
        };
        self.pointer_fact_candidates(&pointer, &key)
            .get(&String::new())
            .cloned()
            .unwrap_or_default()
            .iter()
            .any(|(_, source)| {
                crate::instrumentation::record_deterministic_work(1);
                let Proposition::Predicate {
                    name: source_name,
                    arguments: source_arguments,
                } = source.proposition()
                else {
                    return false;
                };
                name == source_name
                    && arguments.len() == source_arguments.len()
                    && arguments.iter().zip(source_arguments).all(|(left, right)| {
                        crate::instrumentation::record_deterministic_work(1);
                        match (left, right) {
                            (
                                term_source_0 @ Term::ProgramValue(_),
                                term_source_1 @ Term::ProgramValue(_),
                            ) if let Some(left) = term_source_0.pointer_value()
                                && let Some(right) = term_source_1.pointer_value() =>
                            {
                                self.knows_pointer_equation(
                                    WrittenPointerEquality::Pointer([left, right]),
                                    true,
                                )
                            }
                            _ => left == right,
                        }
                    })
            })
    }

    /// The coverage facts of the opaque bounds whose start is `start`, and of
    /// every bounds owner a pointer equality has identified with it.
    pub(in crate::kernel) fn subobject_coverage_facts(
        &self,
        start: &Address,
    ) -> Vec<crate::kernel::Proposition> {
        self.coverage_facts(start, crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX)
    }

    /// The few facts that may show the block of `origin` contains `position`,
    /// for a pointer at `address`: selected by place, however many facts name
    /// the block. The caller decides whether one does.
    pub(in crate::kernel) fn block_coverage_facts(
        &self,
        origin: &Address,
        address: &Address,
        position: &Address,
    ) -> Vec<crate::kernel::Proposition> {
        [
            terms::CoverageKind::BlockPosition,
            terms::CoverageKind::BlockRange,
        ]
        .into_iter()
        .flat_map(|kind| self.coverage_candidates(kind, origin, address, position, 0))
        .collect()
    }

    fn coverage_facts(&self, start: &Address, prefix: &str) -> Vec<crate::kernel::Proposition> {
        use crate::kernel::{Pointer, ProgramType};
        [3, 4]
            .into_iter()
            .flat_map(|arity| {
                let key = terms::PointerFactKey::PredicateShape(
                    prefix.to_string(),
                    arity,
                    0,
                    Pointer::new(start.clone(), ProgramType::Void.ptr()).program_type(),
                );
                self.pointer_fact_candidates(start, &key)
                    .iter()
                    .flat_map(|(_, sources)| sources.iter())
                    .map(|(_, source)| {
                        crate::instrumentation::record_deterministic_work(1);
                        source.proposition().clone()
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn coverage_kind(proposition: &Proposition) -> Option<terms::CoverageKind> {
        let Proposition::Predicate { name, .. } = proposition else {
            return None;
        };
        if name == crate::kernel::BLOCK_REACHES_PREDICATE {
            Some(terms::CoverageKind::BlockPosition)
        } else if name.starts_with(crate::kernel::BLOCK_COVERS_PREDICATE_PREFIX) {
            Some(terms::CoverageKind::BlockRange)
        } else {
            name.starts_with(crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX)
                .then_some(terms::CoverageKind::Member)
        }
    }

    /// The bounds owner a coverage fact names, with the ends of each range it
    /// is filed at. An empty range covers nothing. A claim that a block
    /// contains two positions is found at the second, and between the two.
    fn coverage_extents(proposition: &Proposition) -> Vec<(Address, Address, Address)> {
        let Some([from, to]) = crate::kernel::primitives::claimed_block_position(proposition)
        else {
            return Self::coverage_extent(proposition).into_iter().collect();
        };
        let Proposition::Predicate { arguments, .. } = proposition else {
            return Vec::new();
        };
        let Some(origin) = arguments.first().and_then(Term::pointer_value) else {
            return Vec::new();
        };
        let origin = origin.address();
        [(to, to), (from, to)]
            .map(|(start, end)| (origin.clone(), start.clone(), end.clone()))
            .into()
    }

    fn coverage_extent(proposition: &Proposition) -> Option<(Address, Address, Address)> {
        use crate::kernel::{MachineOperandView, RangeIndexKind, SubobjectBounds};
        let Proposition::Predicate { arguments, .. } = proposition else {
            return None;
        };
        Self::coverage_kind(proposition)?;
        let origin = arguments.first()?.pointer_value()?.address().clone();
        if let Some([_, to]) = SubobjectBounds::claimed_position(proposition) {
            return Some((origin, to.clone(), to.clone()));
        }
        let (start, end) = if let Some(range) = SubobjectBounds::covered_wide_range(proposition) {
            let (start, end) = range.wide_bound_operands()?;
            let at = |index: MachineOperandView<'_>| {
                crate::kernel::range_element_address(
                    range.base(),
                    index,
                    range.element_width(),
                    RangeIndexKind::UInt64,
                )
            };
            (at(start), at(end))
        } else {
            let [_, from, to] = arguments.as_slice() else {
                return None;
            };
            (
                from.pointer_value()?.address().clone(),
                to.pointer_value()?.address().clone(),
            )
        };
        (start != end).then_some((origin, start, end))
    }

    /// The few facts that may cover the `bytes` at `position` for the bounds
    /// `origin` names, stated of a pointer equal to it. They are selected by
    /// place; the caller decides whether one covers. A fact in the origin's
    /// own address class is left out: `subobject_coverage_facts` has it.
    pub(in crate::kernel) fn nearby_coverage_facts(
        &self,
        origin: &Address,
        address: &Address,
        position: &Address,
        bytes: u32,
    ) -> Vec<Proposition> {
        self.coverage_candidates(
            terms::CoverageKind::Member,
            origin,
            address,
            position,
            bytes,
        )
    }

    fn coverage_candidates(
        &self,
        kind: terms::CoverageKind,
        origin: &Address,
        address: &Address,
        position: &Address,
        bytes: u32,
    ) -> Vec<Proposition> {
        let Some(query) = self.prepare_coverage_query(kind, origin, address, position) else {
            return Vec::new();
        };
        let state = self.state.lock().expect("equality graph");
        let facts = state.terms.coverage_candidates(kind, &query, bytes);
        facts
            .iter()
            .map(|source| source.proposition().clone())
            .collect()
    }

    /// Register the terms a coverage lookup reads. `None` if no coverage is
    /// filed under these bounds, or a pointer has no canonical spelling.
    fn prepare_coverage_query(
        &self,
        kind: terms::CoverageKind,
        origin: &Address,
        address: &Address,
        position: &Address,
    ) -> Option<terms::CoverageQuery> {
        let owner = self.register_address(origin);
        let bounds = {
            let mut state = self.state.lock().expect("equality graph");
            let bounds = state.terms.register_bounds_owner(origin);
            if !state.terms.has_coverage(kind, bounds) {
                return None;
            }
            bounds
        };
        for pointer in [address, position] {
            self.register_address(pointer);
        }
        let mut state = self.state.lock().expect("equality graph");
        let operand = state.canonical(address)?;
        let place = state.canonical(position)?;
        Some(state.terms.prepare_coverage_query(
            [owner.0, bounds],
            [&operand, &place],
            &position.offset,
        ))
    }

    /// Call consumers use the same class-bucket mechanism as predicates.
    /// The caller still checks the declared contract's exact call signature.
    /// A contract appears once for each distinct list of values its facts
    /// fix for its value parameters: once for a contract with none.
    pub(in crate::kernel) fn pointer_function_contracts(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = (String, crate::kernel::Proposition)> {
        self.pointer_fact_candidates(pointer, &terms::PointerFactKey::FunctionContracts)
            .iter()
            .map(|(group, sources)| {
                crate::instrumentation::record_deterministic_work(1);
                let name = group
                    .split_once(terms::CONTRACT_VALUES_SEPARATOR)
                    .map_or(group.as_str(), |(name, _)| name);
                (
                    name.to_string(),
                    sources
                        .iter()
                        .next()
                        .expect("nonempty contract sources")
                        .1
                        .proposition()
                        .clone(),
                )
            })
            .collect::<Vec<_>>()
            .into_iter()
    }
}

impl EqualityGraphState {
    /// File a coverage fact by the place of its range. The index is a hint, so
    /// it registers no term and adds no weight: other lookups try the name a
    /// class is represented by, and a hint must not change which one that is.
    /// The cost stays bounded without the weight. A range moves only when its
    /// block joins one at least as heavy.
    fn admit_coverage_range(
        &mut self,
        kind: terms::CoverageKind,
        (origin, owner): (&Address, RegisteredAddress),
        [start, end]: [&Address; 2],
        order: usize,
        source: &std::sync::Arc<dyn terms::PointerFactSource>,
    ) {
        let start = self.canonical(start);
        let end = self.canonical(end);
        let order = u64::try_from(order).expect("pointer fact ordinal");
        self.terms
            .admit_coverage_range(kind, (origin, owner.0), [start, end], order, source);
    }
}
