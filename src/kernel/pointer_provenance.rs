//! Value-origin equality. Address congruence must never enter this index.
use super::Pointer;
use crate::persistent::{PersistentComponents, PersistentMap, PersistentSet};

/// Persistent union by size. Insertion touches two root paths; a branch
/// forks a persistent clone.
#[derive(Clone, Debug)]
pub(super) struct ValueClasses<K: Ord> {
    components: PersistentComponents<K>,
    edges: PersistentMap<K, PersistentSet<K>>,
    /// Reverse admission order, independent of state content hashes.
    ordered_edges: PersistentMap<K, PersistentMap<u64, K>>,
    next_edge: u64,
    representative: PersistentMap<K, K>,
}

impl<K: Ord> Default for ValueClasses<K> {
    fn default() -> Self {
        Self {
            components: Default::default(),
            edges: Default::default(),
            ordered_edges: Default::default(),
            next_edge: 0,
            representative: Default::default(),
        }
    }
}
impl<K: Ord + Clone> ValueClasses<K> {
    pub(super) fn equal(&self, left: &K, right: &K) -> bool {
        left == right || self.components.root(left) == self.components.root(right)
    }
    pub(super) fn representative(&self, value: &K) -> K {
        self.representative
            .get(self.components.root(value))
            .unwrap_or(value)
            .clone()
    }
    /// One stated source for a checked read comparison. An ambiguous neighbor
    /// bucket requires an explicit premise, not a spelling search.
    pub(super) fn unique_direct_alias(&self, value: &K) -> Option<&K> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select provenance alias", 1);
        let neighbors = self.ordered_edges.get(value)?;
        if neighbors.len() != 1 {
            return None;
        }
        neighbors.values().next()
    }
    #[cfg(test)]
    pub(super) fn direct_aliases(&self, value: &K) -> impl Iterator<Item = &K> {
        self.ordered_edges
            .get(value)
            .into_iter()
            .flat_map(|neighbors| neighbors.iter().rev().map(|(_, key)| key))
    }
    pub(super) fn insert(&mut self, left: &K, right: &K, prefer: impl Fn(&K, &K) -> K) {
        if left == right {
            return;
        }
        for (a, b) in [(left, right), (right, left)] {
            let neighbors = self.edges.get(a).cloned().unwrap_or_default();
            if neighbors.contains(b) {
                continue;
            }
            let ordinal = self.next_edge;
            self.next_edge = self
                .next_edge
                .checked_add(1)
                .expect("pointer alias ordinals exhausted");
            let ordered = self.ordered_edges.get(a).cloned().unwrap_or_default();
            self.ordered_edges = self
                .ordered_edges
                .with_inserted(a.clone(), ordered.with_inserted(ordinal, b.clone()));
            self.edges = self
                .edges
                .with_inserted(a.clone(), neighbors.with_value(b.clone()));
        }
        if let Some((root, absorbed)) = self.components.join(left, right) {
            let value = prefer(
                self.representative.get(&root).unwrap_or(&root),
                self.representative.get(&absorbed).unwrap_or(&absorbed),
            );
            self.representative.remove(&absorbed);
            self.representative.insert(root, value);
        }
    }
}

pub(super) fn prefer_pointer(left: &Pointer, right: &Pointer) -> Pointer {
    // A contract supplies the provenance of an opaque incoming value. Its
    // explicit subobject boundary takes precedence over unknown bounds.
    if !left.bounds_are_known() && right.bounds_are_known()
        || matches!(right.address().base, super::AddressBase::Function(_))
            && !matches!(left.address().base, super::AddressBase::Function(_))
    {
        // A complete-value class can expose a concrete callback target even
        // when both the structural read and the target have known root bounds.
        right.clone()
    } else {
        left.clone()
    }
}

#[cfg(test)]
mod tests {
    use crate::kernel::assumptions::PointerDomain;
    use crate::kernel::*;

    #[test]
    fn origin_aliases_follow_admission_not_value_order() {
        let mut graph = super::ValueClasses::default();
        let prefer = |a: &i32, _: &i32| *a;
        graph.insert(&100, &900, prefer);
        graph.insert(&100, &1, prefer);
        let sibling = graph.clone();
        graph.insert(&100, &500, prefer);
        graph.insert(&100, &900, prefer);
        let aliases = |graph: &super::ValueClasses<i32>| {
            graph.direct_aliases(&100).copied().collect::<Vec<_>>()
        };
        assert_eq!(aliases(&graph), [500, 1, 900]);
        assert_eq!(aliases(&sibling), [1, 900]);
        assert!(graph.equal(&100, &900));
        assert!(graph.equal(&100, &500));
        assert!(!sibling.equal(&100, &500));
    }

    fn value(id: u64) -> Pointer {
        Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32Pointer)
    }
    fn equality(a: &Pointer, b: &Pointer) -> Proposition {
        Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&a.clone(), &b.clone()),
            true,
        )
    }
    #[test]
    fn only_true_full_pointer_equalities_supply_numeric_index_equalities() {
        let a = OldMachineTerm::var(Variable(809_998));
        let b = OldMachineTerm::var(Variable(809_999));
        let pointer = |index| {
            Pointer::new(
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::scale_int32(index, 4),
                ),
                ProgramType::Int32Pointer,
            )
        };
        let equality =
            StoredConditionTerm::written_pointer_equal(&pointer(a.clone()), &pointer(b.clone()));
        let context = PureFactContext::new().assume_condition(equality.clone(), true);
        assert!(context.int32_values_known_equal_views(
            crate::kernel::MachineOperandView::Old(&a),
            crate::kernel::MachineOperandView::Old(&b)
        ));
        let unequal = PureFactContext::new().assume_condition(equality, false);
        assert!(!unequal.int32_values_known_equal_views(
            crate::kernel::MachineOperandView::Old(&a),
            crate::kernel::MachineOperandView::Old(&b)
        ));
    }

    #[test]
    fn a_proven_null_address_denotes_the_unique_null_value() {
        let pointer = value(810_000);
        let null = Pointer::new(Address::null(), ProgramType::Int32Pointer);
        let empty = PureFactContext::new();
        assert!(!empty.pointer_provenance_match(&pointer, &null));
        let context = empty.assume_condition_field(
            StoredConditionTerm::address_equal(&pointer.address().clone(), &Address::null()),
            true,
        );
        assert!(context.pointer_provenance_match(&pointer, &null));
        assert!(crate::kernel::resource_arguments_proven_equal(
            &ProgramValue::Pointer(pointer).into(),
            &ProgramValue::Pointer(null).into(),
            &context,
        ));
    }

    #[test]
    fn address_equality_preserves_memory_aliasing_without_granting_provenance() {
        let a = value(810_001);
        let b = value(810_002);
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&a.address().clone(), &b.address().clone()),
            true,
        );
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            MemoryRange::from_pointer_value(
                &b,
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(0)),
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(1)),
                4,
            ),
        ));
        assert!(context.pointers_known_equal(a.address(), b.address()));
        assert!(resources.permits_memory_read(a.address(), 4, &context));
        assert!(!resources.permits_designated_memory_read(
            a.address(),
            Some(a.access_provenance()),
            4,
            &context
        ));
        assert!(
            resources
                .designated_memory_write_range(
                    a.address(),
                    Some(a.access_provenance()),
                    4,
                    &context
                )
                .is_none()
        );
        let linked = context.clone().assume_proposition(equality(&a, &b));
        assert!(resources.permits_designated_memory_read(
            a.address(),
            Some(a.access_provenance()),
            4,
            &linked
        ));
        assert!(
            resources
                .designated_memory_write_range(a.address(), Some(a.access_provenance()), 4, &linked)
                .is_some()
        );
    }
    #[test]
    fn equality_of_widened_views_does_not_widen_the_original_input() {
        let input = value(815_001);
        let parent = value(815_002);
        let byte_view = input.clone().with_root_bounds();
        let parent_view = parent.clone().with_root_bounds();
        let context = PureFactContext::new().assume_proposition(equality(&byte_view, &parent_view));
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            MemoryRange::from_pointer_value(
                &parent,
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(0)),
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(2)),
                4,
            ),
        ));
        assert!(context.provenance_equal(input.provenance(), parent.provenance()));
        assert!(!resources.permits_designated_memory_read(
            input.address(),
            Some(input.access_provenance()),
            4,
            &context
        ));
        assert!(resources.permits_designated_memory_read(
            byte_view.address(),
            Some(byte_view.access_provenance()),
            4,
            &context
        ));
        let split = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_memory(MemoryRange::from_pointer_value(
                &input,
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(0)),
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(1)),
                4,
            )))
            .unchecked_with_fact(ResourceFact::own_memory(MemoryRange::from_pointer_value(
                &parent,
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(1)),
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(2)),
                4,
            )))
            .normalized(&context);
        let sibling = input.address().offset_by_bytes(4);
        assert!(!split.permits_designated_memory_read(
            &sibling,
            Some(input.access_provenance()),
            4,
            &context
        ));
        let selected = byte_view.with_bounds(Some(SubobjectBounds::new(
            input.address().clone(),
            crate::kernel::MachineOperandView::Old(&4u32.into()),
        )));
        let selected_resources = ResourceContext::new().unchecked_with_fact(
            ResourceFact::own_memory(MemoryRange::from_pointer_value(
                &selected,
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(0)),
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(1)),
                4,
            )),
        );
        assert!(!selected_resources.permits_designated_memory_read(
            input.address(),
            Some(input.access_provenance()),
            4,
            &context
        ));
    }

    #[test]
    fn origin_support_handles_cycles_and_reverse_edges() {
        let a = value(820_001);
        let b = value(820_002);
        let c = value(820_003);
        let ab = equality(&a, &b);
        let ba = equality(&b, &a);
        let bc = equality(&b, &c);
        let context = PureFactContext::new()
            .assume_proposition(ab)
            .assume_proposition(ba)
            .assume_proposition(bc.clone());
        assert!(context.provenance_equal(a.provenance(), c.provenance()));
        let bc_only = PureFactContext::new().assume_proposition(bc);
        assert!(!bc_only.provenance_equal(a.provenance(), c.provenance()));
        assert!(bc_only.provenance_equal(b.provenance(), c.provenance()));
    }
    #[test]
    fn a_narrowed_read_does_not_narrow_its_enclosing_pointer() {
        let parent = value(824_001);
        let member = parent.clone().with_bounds(Some(SubobjectBounds::new(
            parent.address().clone(),
            crate::kernel::MachineOperandView::Old(&4u32.into()),
        )));
        let retained_state = crate::kernel::intern_memory(SymbolicMemory::new());
        let cell = Address::symbolic(Variable(824_002));
        let read_address = Address::symbolic(Variable(824_003));
        let read = Pointer::from_read(
            read_address,
            ProgramType::Int32Pointer,
            &retained_state,
            &cell,
        );
        let context = PureFactContext::new().assume_proposition(equality(&read, &member));
        assert!(matches!(
            context.pointer_domain(&read),
            PointerDomain::Selected(_)
        ));
        assert_eq!(context.pointer_domain(&parent), PointerDomain::Unknown);
        assert!(!context.contains_known(&equality(&parent, &member)));
        assert!(!context.pointer_provenance_match(&parent, &read));
    }

    #[test]
    fn equal_storage_addresses_preserve_a_complete_pointer_reads_provenance() {
        let a = value(825_001);
        let b = value(825_002);
        let retained_state = crate::kernel::intern_memory(SymbolicMemory::new());
        let x = Pointer::from_read(
            Address::symbolic(Variable(825_003)),
            ProgramType::Int32Pointer,
            &retained_state,
            a.address(),
        );
        let y = Pointer::from_read(
            Address::symbolic(Variable(825_004)),
            ProgramType::Int32Pointer,
            &retained_state,
            b.address(),
        );
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&a.address().clone(), &b.address().clone()),
            true,
        );
        assert!(!context.provenance_equal(a.provenance(), b.provenance()));
        assert!(context.provenance_equal(x.provenance(), y.provenance()));
    }

    #[test]
    fn pointer_value_equality_combines_with_a_scalar_offset_equality() {
        let a = value(830_001);
        let b = value(830_002);
        let offset = OldMachineTerm::var(Variable(830_003));
        let facts = [
            equality(&a, &b),
            Proposition::condition_is(
                StoredConditionTerm::int32_equal(offset.clone(), 0u32.into()),
                true,
            ),
        ];
        let context = facts.iter().fold(PureFactContext::new(), |c, f| {
            c.assume_proposition(f.clone())
        });
        let displaced = a.clone().with_address(a.address().offset_by_typed_elements(
            crate::kernel::MachineOperandView::Old(&offset),
            4,
            false,
            false,
        ));
        let goal = equality(&displaced, &b);
        assert!(context.pointer_provenance_match(&displaced, &b));
        assert!(context.pointers_known_equal(displaced.address(), b.address()));
        assert!(context.contains_known(&goal));
        let proof_facts = crate::kernel::proof::PureFactStore::from_ordered(&facts);
        assert!(
            crate::kernel::proof::fact_reasoning::normalize_using_conditions(
                &goal,
                &[],
                &proof_facts
            )
            .is_ok()
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/kernel/pointer_provenance/tests.rs");
}
