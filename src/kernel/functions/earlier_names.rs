//! What a block that a resource hides was called before the resource was
//! renewed.
//!
//! A held instance gets a new number where another owner had it, where arms
//! meet and at a loop's head, and with it the pointers it hides get new names.
//! The block may still be the one an earlier name is of. Nothing says so, so
//! no fact ties the names, but a free of the block under its new name has to
//! end the earlier ones too. The path records which instances each new one
//! succeeds, and this module follows that record from a name to the earlier
//! ones.

use super::*;
use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};

/// The witness a hidden pointer's name is of.
#[derive(Clone, Copy)]
struct NamedWitness {
    key: u64,
    index: usize,
    instance: HeldInstance,
}

static WITNESSES: LazyLock<Mutex<HashMap<Variable, NamedWitness>>> = LazyLock::new(Mutex::default);

/// The name of witness `index` of the body `key` hashes, in `instance`.
pub(super) fn witness_name(key: u64, index: usize, instance: HeldInstance) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut hasher);
    index.hash(&mut hasher);
    instance.hash(&mut hasher);
    let name = hasher.finish();
    WITNESSES.lock().expect("witness names").insert(
        hidden_pointer(name),
        NamedWitness {
            key,
            index,
            instance,
        },
    );
    name
}

pub(super) fn hidden_pointer(name: u64) -> Variable {
    Variable::produced(crate::kernel::Producer::ResourceWitness, name)
}

impl ExecutionState {
    /// What the block at `block` may have been called before, for a free of
    /// it. A name that already counts as freed ends the search, as its own
    /// earlier names were recorded with it. The work is one visit for each
    /// instance the block's succeeds since then.
    pub(in crate::kernel) fn earlier_names_of(
        &self,
        block: &Address,
        assumptions: &PureFactContext,
    ) -> Vec<Address> {
        let link = self.path_link();
        if !link.renews_instances() {
            return Vec::new();
        }
        let mut earlier = Vec::new();
        let mut reached = BTreeSet::new();
        let mut pending = vec![block.clone()];
        while let Some(address) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let spellings = std::iter::once(&address)
                .chain(assumptions.aliased_pointers_on_line_of(&address))
                .filter_map(|spelling| Some((hidden_pointer_block(spelling)?, spelling.clone())))
                .collect::<Vec<_>>();
            for (variable, spelling) in spellings {
                if !reached.insert(variable) {
                    continue;
                }
                let witness = (WITNESSES.lock().expect("witness names"))
                    .get(&variable)
                    .copied();
                let renamed = witness.into_iter().flat_map(|witness| {
                    link.succeeded_by(witness.instance)
                        .into_iter()
                        .map(move |instance| {
                            let name = witness_name(witness.key, witness.index, instance);
                            let pointer = link
                                .chosen_witness(name)
                                .cloned()
                                .unwrap_or_else(|| Address::symbolic(hidden_pointer(name)));
                            let offset = pointer.offset.clone();
                            (pointer, offset)
                        })
                });
                let names = renamed
                    .map(|(pointer, offset)| {
                        pointer.with_offset(AddressOffset::add(offset, spelling.offset.clone()))
                    })
                    .chain(link.continued_blocks(variable).iter().cloned())
                    .collect::<Vec<_>>();
                for name in names {
                    if !self.memory().is_recorded_freed(&name) {
                        earlier.push(name.clone());
                        pending.push(name);
                    }
                }
            }
        }
        earlier
    }

    /// Records the earlier names of a block freed here as possibly freed,
    /// except one of memory still held.
    pub(in crate::kernel) fn free_earlier_names_of(
        &mut self,
        block: &Address,
        bytes: &AllocationSize,
        assumptions: &PureFactContext,
    ) {
        let earlier = self
            .earlier_names_of(block, assumptions)
            .into_iter()
            .filter(|name| !self.resources().holds_byte_at(name, assumptions))
            .map(|name| (name, bytes.clone()))
            .collect();
        self.note_possibly_freed(earlier);
    }
}
