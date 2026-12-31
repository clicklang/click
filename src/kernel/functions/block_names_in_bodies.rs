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
            let pointers = PureFactContext::stated_pointer_equality(&part);
            let sides = match &pointers {
                Some((left, right)) => [left.address(), right.address()],
                // Pointers with one address are one name for the block.
                None => {
                    match crate::kernel::machine_integer::comparison::stated_equal_addresses(&part)
                    {
                        Some(sides) => sides,
                        None => continue,
                    }
                }
            };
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

    /// The other names of the block at `base`: those the bodies give it, those a
    /// cell it was read from had before, as `names_before_kept_calls` finds them
    /// in what `held` gives, and those either kind gives the other. A body may
    /// speak of the cell as it was before a store that `base` was read after.
    /// Each name of the bodies is met once.
    pub(in crate::kernel) fn of<'a>(
        &self,
        base: &Address,
        held: impl Fn() -> &'a ResourceContext,
        assumptions: &PureFactContext,
    ) -> Vec<Address> {
        Self::in_any(&[self], base, |name| {
            // Only an address read from a cell had names before.
            name.as_loaded_value()?;
            Some(crate::kernel::eval::names_before_kept_calls(
                name,
                held(),
                assumptions,
            ))
        })
    }

    /// The other names of the block at `base` that `bodies`, each read on its own,
    /// state now: one may name the block by what another names. They say where the
    /// block is, so none is a name from before. One lookup for each name in each.
    pub(in crate::kernel) fn stated_in_any(bodies: &[&Self], base: &Address) -> Vec<Address> {
        Self::in_any(bodies, base, |_| None)
    }

    fn in_any(
        bodies: &[&Self],
        base: &Address,
        before: impl Fn(&Address) -> Option<Vec<Address>>,
    ) -> Vec<Address> {
        // A name the walk found ends there: its own walk would only go on where
        // this one stopped, past the number of steps it is allowed.
        let mut names = vec![(base.clone(), true)];
        let mut seen = BTreeSet::from([base.clone()]);
        let mut classes = BTreeSet::new();
        let mut next = 0;
        while let Some((name, walks)) = names.get(next).cloned() {
            next += 1;
            let mut found = Vec::new();
            for (place, body) in bodies.iter().enumerate() {
                if body.by_class.is_empty() {
                    continue;
                }
                crate::instrumentation::record_deterministic_work(1);
                let class = body.stated.numeric_address_class(&name);
                if classes.insert((place, class)) {
                    let stated = body.by_class.get(&class).into_iter().flatten();
                    found.extend(stated.map(|name| (name.clone(), true)));
                }
            }
            if walks && let Some(before) = before(&name) {
                found.extend(before.into_iter().map(|name| (name, false)));
            }
            for (name, walks) in found {
                if seen.insert(name.clone()) {
                    names.push((name, walks));
                }
            }
        }
        names.into_iter().skip(1).map(|(name, _)| name).collect()
    }
}
