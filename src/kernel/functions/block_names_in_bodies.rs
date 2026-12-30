//! The names that the facts of resource bodies give a block.
//!
//! With `fact o->p == q`, the block at `o->p` is the one at `q` too, and the
//! caller may know a pointer into it only by such a field. The names only
//! refuse uses of pointers into a block that is freed, or may be.

use super::*;

/// The pointers that the bodies of some resources state equal to another.
pub(in crate::kernel) struct BlockNamesInBodies {
    by_class: BTreeMap<u64, Vec<Address>>,
    /// What gives the classes: the facts of the bodies beside the caller's.
    stated: PureFactContext,
}

impl BlockNamesInBodies {
    /// `facts` are what the bodies state, as `with_instances_opened` gives them,
    /// and `known` is what the caller knows about pointers with them open.
    pub(in crate::kernel) fn stated_by(facts: &[Proposition], known: &PureFactContext) -> Self {
        let mut parts = Vec::new();
        for fact in facts {
            crate::kernel::assumptions::collect_proposition_conjuncts(fact, &mut parts);
        }
        let mut stated = known.clone();
        let mut names = Vec::new();
        for part in parts {
            crate::instrumentation::record_deterministic_work(1);
            let Some((left, right)) = PureFactContext::stated_pointer_equality(&part) else {
                continue;
            };
            let sides = [left.address(), right.address()];
            names.extend(sides.map(Address::clone));
            // `o->p + 1 == q` names the block at `o->p` by `q - 1`.
            for (this, other) in [(sides[0], sides[1]), (sides[1], sides[0])] {
                if let Some(bytes) = this.offset.as_const()
                    && bytes != 0
                    && let Some(back) = bytes.checked_neg()
                {
                    names.push(other.with_offset(AddressOffset::add(
                        other.offset.clone(),
                        AddressOffset::constant(back),
                    )));
                }
            }
            stated = stated.assume_proposition(part);
        }
        let mut by_class = BTreeMap::<_, Vec<_>>::new();
        for name in names {
            let class = stated.numeric_address_class(&name);
            by_class.entry(class).or_default().push(name);
        }
        Self { by_class, stated }
    }

    /// The other names of the block at `base`: one index lookup.
    pub(in crate::kernel) fn of(&self, base: &Address) -> Vec<Address> {
        if self.by_class.is_empty() {
            return Vec::new();
        }
        self.by_class
            .get(&self.stated.numeric_address_class(base))
            .into_iter()
            .flatten()
            .filter(|name| *name != base)
            .cloned()
            .collect()
    }
}
