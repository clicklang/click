//! What a block that a resource hides was called before the resource was
//! renewed.
//!
//! A held instance gets a new number where another owner had it, where arms
//! meet and at a loop's head, and with it the pointers it hides get new names.
//! The block may still be the one an earlier name is of. Nothing says so, so
//! no fact ties the names, but a free of the block under its new name has to
//! end the earlier ones too. The path records which instances each new one
//! may be, and this module follows that record from a name to the earlier ones.
//!
//! The record names what is known. All that a call or a loop is given may be in
//! each resource it gives back, and a resource with no record may be any the
//! path has named. Only what a contract or an invariant shows leaves a name
//! out.

use super::*;
use crate::kernel::eval::reads_before_kept_step;
use crate::kernel::program_point::{InstanceOrigin, PathLink};
use std::collections::HashMap;
use std::collections::btree_map::Entry;
use std::sync::{LazyLock, Mutex};

/// The witness a hidden pointer's name is of.
#[derive(Clone, Copy)]
struct NamedWitness {
    index: usize,
    instance: HeldInstance,
    name: u64,
}

#[derive(Default)]
struct Witnesses {
    of: HashMap<Variable, NamedWitness>,
    /// The names of what each instance hides. One pointer has several when the
    /// arguments of its resource have been written in several ways.
    names: HashMap<HeldInstance, BTreeSet<(usize, Variable)>>,
}

static WITNESSES: LazyLock<Mutex<Witnesses>> = LazyLock::new(Mutex::default);

/// The name of witness `index` of the body `key` hashes, in `instance`.
pub(super) fn witness_name(key: u64, index: usize, instance: HeldInstance) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut hasher);
    index.hash(&mut hasher);
    instance.hash(&mut hasher);
    let name = hasher.finish();
    let variable = hidden_pointer(name);
    let mut witnesses = WITNESSES.lock().expect("witness names");
    let witness = NamedWitness {
        index,
        instance,
        name,
    };
    if witnesses.of.insert(variable, witness).is_none() {
        let names = witnesses.names.entry(instance).or_default();
        names.insert((index, variable));
    }
    name
}

pub(super) fn hidden_pointer(name: u64) -> Variable {
    Variable::produced(crate::kernel::Producer::ResourceWitness, name)
}

/// The pointers `instance` hides at `index`, or at every index.
fn pointers_hidden_in(
    link: &PathLink,
    instance: HeldInstance,
    index: Option<usize>,
) -> Vec<Address> {
    let witnesses = WITNESSES.lock().expect("witness names");
    let names = witnesses.names.get(&instance).into_iter().flatten();
    names
        .filter(|(at, _)| index.is_none_or(|index| *at == index))
        .map(|(_, variable)| {
            crate::instrumentation::record_deterministic_work(1);
            link.chosen_witness(witnesses.of[variable].name)
                .cloned()
                .unwrap_or_else(|| Address::symbolic(*variable))
        })
        .collect()
}

/// The names a block was shown not to have, on every way the search has come
/// to a place. A place is visited again only when a new way shows fewer, and
/// then shows none: what is left out must be shown on each way, and three
/// visits bound the work.
#[derive(Clone)]
struct ShownApart {
    names: imbl::OrdSet<Address>,
    visits: u8,
}

/// Sets this small are compared name by name.
const COMPARED_NAMES: usize = 16;

impl ShownApart {
    /// What to visit the place with, now that another way there shows `names`,
    /// or `None` when that is nothing new.
    fn meet(&mut self, names: &imbl::OrdSet<Address>) -> Option<imbl::OrdSet<Address>> {
        if self.names.is_empty() || self.names.ptr_eq(names) {
            return None;
        }
        let both = if self.visits > 1 || names.len().min(self.names.len()) > COMPARED_NAMES {
            imbl::OrdSet::new()
        } else {
            let (few, many) = if names.len() < self.names.len() {
                (names, &self.names)
            } else {
                (&self.names, names)
            };
            crate::instrumentation::record_deterministic_work(few.len());
            few.iter()
                .filter(|name| many.contains(*name))
                .cloned()
                .collect()
        };
        if both.len() == self.names.len() {
            return None;
        }
        self.visits += 1;
        self.names = both.clone();
        Some(both)
    }
}

/// What ends with a block.
#[derive(Default)]
pub(in crate::kernel) struct EarlierNames {
    pub(in crate::kernel) names: Vec<Address>,
    /// The instances the search went through, when it left no name out: once
    /// `names` count as freed, these have none that does not. Empty otherwise.
    pub(in crate::kernel) ended: Vec<HeldInstance>,
}

/// The blocks of each size, for one search each, in the order given.
pub(in crate::kernel) fn blocks_by_size(
    blocks: Vec<(Address, AllocationSize)>,
) -> Vec<(AllocationSize, Vec<Address>)> {
    let mut at = HashMap::new();
    let mut by_size = Vec::<(AllocationSize, Vec<Address>)>::new();
    for (block, bytes) in blocks {
        crate::instrumentation::record_deterministic_work(1);
        let index = *at.entry(bytes.clone()).or_insert_with(|| {
            by_size.push((bytes, Vec::new()));
            by_size.len() - 1
        });
        by_size[index].1.push(block);
    }
    by_size
}

impl EarlierNames {
    /// Only the names that `ends` holds of.
    pub(in crate::kernel) fn only(mut self, ends: impl Fn(&Address) -> bool) -> Self {
        let found = self.names.len();
        self.names.retain(ends);
        if self.names.len() < found {
            self.ended.clear();
        }
        self
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Earlier {
    Block(Address),
    /// What this cell held before a step that kept it.
    Read(Address),
    /// What this instance hides, at any depth.
    In(HeldInstance),
    /// What any instance of the path hides.
    Anything,
}

/// Whether one of `held` holds `instance`, by itself or inside another.
fn is_still_held(link: &PathLink, instance: HeldInstance, held: &[&ResourceContext]) -> bool {
    let mut next = Some(instance);
    while let Some(instance) = next {
        crate::instrumentation::record_deterministic_work(1);
        if held.iter().any(|held| held.holds_instance(instance)) {
            return true;
        }
        next = (link.nested_in(instance)).or_else(|| instance.place().map(|(outer, _)| outer));
    }
    false
}

fn witness_of(variable: Variable) -> Option<NamedWitness> {
    let witnesses = WITNESSES.lock().expect("witness names");
    witnesses.of.get(&variable).copied()
}

impl ExecutionState {
    /// The names that end with the blocks at `blocks`, theirs included. Every way a block can end
    /// asks this: a `free`, a call that takes or may take it, and a loop whose
    /// passes may end it.
    ///
    /// The path says of each instance which it may have been
    /// ([`InstanceOrigin`]), and where it does not say, that is any the path
    /// has named. A name is left out only when the block it was last shown to
    /// be is one that `held` still has. A name that already counts as freed
    /// ends the search, as its own earlier names were recorded with it.
    ///
    /// The work is one visit for each instance the blocks' may have been since
    /// then, and all of the path's when one is unknown. The caller records what
    /// ended ([`PathLink::record_ended`]), so that no later search repeats it.
    pub(in crate::kernel) fn earlier_names_of(
        &self,
        blocks: impl IntoIterator<Item = Address>,
        assumptions: &PureFactContext,
        held: &[&ResourceContext],
    ) -> EarlierNames {
        let blocks = blocks.into_iter().map(Earlier::Block).collect();
        self.earlier_names(blocks, assumptions, held)
    }

    /// Every name of what `instances` hide.
    pub(super) fn names_hidden_in(
        &self,
        instances: &[HeldInstance],
        assumptions: &PureFactContext,
        held: &[&ResourceContext],
    ) -> EarlierNames {
        let all = instances.iter().copied().map(Earlier::In).collect();
        self.earlier_names(all, assumptions, held)
    }

    /// The names of the pointer that `block` names, in the instance it is of.
    pub(super) fn names_of_same_witness(&self, block: &Address) -> Vec<Address> {
        let witness = hidden_pointer_block(block).and_then(witness_of);
        witness.map_or_else(Vec::new, |witness| {
            pointers_hidden_in(self.path_link(), witness.instance, Some(witness.index))
        })
    }

    /// Whether the block that `variable` hid is shown to be in something `held`
    /// has.
    fn is_kept_in(&self, variable: Variable, held: &[&ResourceContext]) -> bool {
        let link = self.path_link();
        let mut next = Some(variable);
        let mut seen = BTreeSet::new();
        while let Some(variable) = next.filter(|variable| seen.insert(*variable)) {
            crate::instrumentation::record_deterministic_work(1);
            if witness_of(variable)
                .is_some_and(|witness| is_still_held(link, witness.instance, held))
            {
                return true;
            }
            next = link.kept_as(variable);
        }
        false
    }

    fn earlier_names(
        &self,
        asked: Vec<Earlier>,
        assumptions: &PureFactContext,
        held: &[&ResourceContext],
    ) -> EarlierNames {
        let link = self.path_link();
        let first: BTreeSet<_> = asked.iter().cloned().collect();
        let mut pending: Vec<_> = asked
            .into_iter()
            .map(|earlier| (earlier, imbl::OrdSet::new()))
            .collect();
        let mut names = BTreeSet::new();
        let mut left_one_out = false;
        let mut reached = BTreeMap::<_, ShownApart>::new();
        while let Some((earlier, not)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let not = match reached.entry(earlier.clone()) {
                Entry::Occupied(mut before) => match before.get_mut().meet(&not) {
                    Some(not) => not,
                    None => continue,
                },
                Entry::Vacant(first) => {
                    let (names, visits) = (not.clone(), 1);
                    first.insert(ShownApart { names, visits });
                    not
                }
            };
            let asked = first.contains(&earlier);
            let mut found = Vec::new();
            match earlier {
                Earlier::Block(address) => {
                    if !asked {
                        if self.memory().is_recorded_freed(&address) {
                            continue;
                        }
                        if not.contains(&address)
                            || hidden_pointer_block(&address)
                                .is_some_and(|variable| self.is_kept_in(variable, held))
                        {
                            left_one_out = true;
                            continue;
                        }
                    }
                    names.insert(address.clone());
                    let equal =
                        assumptions.stated_pointers_in_new_class(&address, &mut BTreeSet::new());
                    let same: BTreeSet<_> = std::iter::once(&address)
                        .chain(assumptions.aliased_pointers_on_line_of(&address))
                        .chain(&equal)
                        .collect();
                    // What was read there before a call, a loop or a store that
                    // kept the cell is of the same block.
                    let reads = same.iter().filter(|read| read.as_loaded_value().is_some());
                    found.extend(reads.map(|read| Earlier::Read((*read).clone())));
                    let hidden: BTreeSet<_> =
                        same.into_iter().filter_map(hidden_pointer_block).collect();
                    for variable in hidden {
                        let Some(witness) = witness_of(variable) else {
                            found.push(Earlier::Anything);
                            continue;
                        };
                        // The whole of what was opened: its bodies tie the
                        // pointers of one to those of another.
                        let mut outermost = witness.instance;
                        while let Some((outer, _)) = outermost.place() {
                            crate::instrumentation::record_deterministic_work(1);
                            outermost = outer;
                        }
                        found.push(Earlier::In(outermost));
                        let before = link.kept_from(variable).iter().cloned();
                        found.extend(before.map(Earlier::Block));
                    }
                }
                Earlier::Read(read) => {
                    let steps = held
                        .iter()
                        .flat_map(|held| reads_before_kept_step(&read, held, assumptions));
                    for before in steps {
                        // The free that recorded this one looked further back.
                        if before.read != before.value
                            && !self.memory().is_recorded_freed(&before.value)
                        {
                            found.push(Earlier::Read(before.read));
                        }
                        found.push(Earlier::Block(before.value));
                    }
                }
                Earlier::In(instance) => {
                    let origin = link.origin_of(instance);
                    if origin == InstanceOrigin::Ended {
                        continue;
                    }
                    if !asked && is_still_held(link, instance, held) {
                        left_one_out = true;
                        continue;
                    }
                    let hidden = pointers_hidden_in(link, instance, None);
                    found.extend(hidden.into_iter().map(Earlier::Block));
                    let inner = instance.inner().into_iter();
                    let inner = inner.chain(link.nested_instances(instance));
                    found.extend(inner.map(Earlier::In));
                    match origin {
                        InstanceOrigin::New | InstanceOrigin::Folded | InstanceOrigin::Ended => {}
                        InstanceOrigin::Given(given, others) => {
                            // This one hides none of `others`, unless its own
                            // witness, found above, was shown to be one.
                            let not = not.clone().union(others);
                            let instances = given.instances.iter().copied().map(Earlier::In);
                            let names = given.names.iter().cloned().map(Earlier::Block);
                            let unknown = given.unknown.then_some(Earlier::Anything);
                            let given = instances.chain(names).chain(unknown);
                            pending.extend(given.map(|earlier| (earlier, not.clone())));
                        }
                        InstanceOrigin::Unknown => found.push(Earlier::Anything),
                    }
                }
                Earlier::Anything => {
                    let listed = link.listed_instances();
                    found.extend(listed.into_iter().map(Earlier::In));
                }
            }
            pending.extend(found.into_iter().map(|earlier| (earlier, not.clone())));
        }
        let ended = reached.into_keys().filter_map(|earlier| match earlier {
            // One at a clause of another ends with the other.
            Earlier::In(instance) if !left_one_out && instance.place().is_none() => Some(instance),
            _ => None,
        });
        EarlierNames {
            names: names.into_iter().collect(),
            ended: ended.collect(),
        }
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
            .earlier_names_of([block.clone()], assumptions, &[self.resources()])
            .only(|name| !self.resources().holds_byte_at(name, assumptions));
        let names = earlier.names.into_iter();
        self.note_possibly_freed(names.map(|name| (name, Some(bytes.clone()))).collect());
        self.path_link_mut().record_ended(earlier.ended);
    }
}
