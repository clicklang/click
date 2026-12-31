//! Whether a range may hold bytes of an object that is still unwritten.
//!
//! An unwritten object is recorded at the address its clause named, such as
//! `p + n` for `uninitialized(p[n..m])`. A range can meet it without starting
//! in it, and can name it from another index or through an equal pointer. The
//! two are apart only when their offsets from one root pointer prove it;
//! anything undecided counts as meeting.

use super::*;
use crate::kernel::assumptions::{index_comparison, wide_index_comparison};
use crate::kernel::primitives::{
    ReadAuthority, byte_offset_bounds, exact_shifted_range, indexed_byte_bounds,
    offset_stem_and_constant,
};

/// Whether some byte of `range` may belong to an unwritten object rooted at
/// the pointer that names the range, or at one the facts state equal to it.
/// Objects rooted elsewhere are held by resources of their own, which a
/// function that returns the range has to show: `returned_by` is what it holds.
pub(super) fn range_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    range: &MemoryRange,
    returned_by: Option<(
        [&ResourceContext; 2],
        &crate::kernel::program_point::PathLink,
    )>,
    assumptions: &PureFactContext,
) -> bool {
    if !memory.has_unwritten_objects_in_block(&range.base().base) {
        return false;
    }
    let bases = base_spellings(range.base(), assumptions);
    range_from_may_meet_unwritten_object(memory, bases, range, returned_by, None, assumptions)
}

/// The same, given the spellings of the range's pointer. `beside` is what is
/// held apart from the owner of the range: an object owned there is not in it.
fn range_from_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    bases: Vec<Address>,
    range: &MemoryRange,
    returned_by: Option<(
        [&ResourceContext; 2],
        &crate::kernel::program_point::PathLink,
    )>,
    beside: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> bool {
    let block = &range.base().base;
    let inner = InnerSpellings::of(bases, assumptions);
    let apart_needs_every_object = returned_by.is_some();
    let mut apart = returned_by.map(|(held, _)| apart_by_owners(held, range, assumptions));
    let mut meets =
        |(object, size): (&Address, u32)| {
            // An equality that places the object settles it, as for a read.
            inner
                .put_unwritten(memory, range, object, size, assumptions)
                .or_else(|| {
                    InnerSpellings::placed_by_index(&inner.bases, object, assumptions)
                        .put_unwritten(memory, range, object, size, assumptions)
                })
                .unwrap_or_else(|| {
                    let meets = if same_root(&inner.bases, object).next().is_some() {
                        object_may_meet(&inner.bases, range, object, size, assumptions)
                            && !beside
                                .is_some_and(|held| held.owns_object(object, size, assumptions))
                    } else {
                        apart.as_mut().is_some_and(|apart| {
                            // The owners of a length that varies are often not found.
                            let unknown = || range.constant_byte_count().is_none();
                            !apart(object, size).unwrap_or_else(unknown)
                        })
                    };
                    meets
                    // One written whole since is unwritten nowhere.
                    && !bytes_are_written(memory, std::slice::from_ref(object), size, assumptions)
                    // A function may state it, as after a copy of written bytes.
                    && !returned_by.is_some_and(|(_, point)| {
                        call_initialization::every_value_is_written(
                            memory, point, object, size, assumptions,
                        )
                    })
                })
        };
    // Without owners to ask, an object under another pointer counts only where
    // an equality places it. One can name it from its own side alone, as
    // `r == q + i` does, and then it names an address computed from `q` too.
    let every_object = apart_needs_every_object
        || inner
            .bases
            .iter()
            .filter(|base| base.base == *block)
            .any(|base| assumptions.states_equality_by_index_from(&base.object_base()));
    if every_object {
        return memory.unwritten_objects_in_block(block).any(meets);
    }
    inner
        .roots_in(block)
        .iter()
        .any(|root| memory.unwritten_objects_rooted_at(root).any(&mut meets))
}

/// The same for a range a function returns and unwritten objects of other
/// blocks, such as a parameter's beside a global. Only what the function owns
/// tells the two apart: another name for the range proves nothing. Holding
/// both at once, at its return or at its entry, shows them apart for good.
pub(super) fn returned_range_may_meet_unwritten_object_elsewhere(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    held: [&ResourceContext; 2],
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    let mut apart = apart_by_owners(held, range, assumptions);
    memory.any_unwritten_object_elsewhere(&range.base().base, |object, size| {
        apart(object, size) != Some(true)
            && !bytes_are_written(memory, std::slice::from_ref(object), size, assumptions)
            && !call_initialization::every_value_is_written(
                memory,
                point,
                object,
                size,
                assumptions,
            )
    })
}

/// Whether owners of `range` in one of `held` hold none of an object's bytes,
/// or `None` when no owner is found. Each is looked up once.
fn apart_by_owners<'a>(
    held: [&'a ResourceContext; 2],
    range: &'a MemoryRange,
    assumptions: &'a PureFactContext,
) -> impl FnMut(&Address, u32) -> Option<bool> + 'a {
    let mut owners = held.map(|held| (held, None));
    move |object, size| {
        let found = owners.iter_mut().filter_map(|(held, owners)| {
            let owners = owners.get_or_insert_with(|| held.owners_of_range(range, assumptions));
            Some(owners.as_ref()?.are_apart_from(object, size, assumptions))
        });
        found.reduce(|one, other| one || other)
    }
}

/// Where the equalities about addresses of one pointer put other pointers:
/// `z == p` puts `z + 2` inside `*p`, and so does `z + 2 == p + 2`.
struct InnerSpellings {
    /// The equal spellings of the pointer asked about.
    bases: Vec<Address>,
    inner: Vec<InnerSpelling>,
}

struct InnerSpelling {
    /// The pointer asked about, as `on_line` is spelled from it.
    base: Address,
    on_line: Address,
    alias: Address,
}

impl InnerSpellings {
    /// `bases` are the spellings of the pointer. Visits the equalities that
    /// name a constant displacement of one, or of the pointer it is an
    /// element of.
    fn of(bases: Vec<Address>, assumptions: &PureFactContext) -> Self {
        let mut inner = Vec::new();
        if let Some((pointer, aliases)) = bases.split_first() {
            inner.extend(aliases.iter().map(|alias| InnerSpelling {
                base: pointer.clone(),
                on_line: pointer.clone(),
                alias: alias.clone(),
            }));
        }
        for base in &bases {
            let root = base.object_base();
            let own_line = (root != *base).then_some(base);
            for on_line in std::iter::once(&root)
                .chain(own_line)
                .flat_map(|line| assumptions.aliased_pointers_on_line_of(line))
                // `bases` already holds what is stated of these two.
                .filter(|on_line| **on_line != root && *on_line != base)
            {
                for alias in base_spellings(on_line, assumptions).into_iter().skip(1) {
                    inner.push(InnerSpelling {
                        base: base.clone(),
                        on_line: on_line.clone(),
                        alias,
                    });
                }
            }
        }
        Self { bases, inner }
    }

    /// The pointers in `block` that name the one asked about, or that an
    /// equality puts on its line: an object under any other is placed by none.
    fn roots_in(&self, block: &AddressBase) -> BTreeSet<Address> {
        let aliases = self.inner.iter().map(|inner| &inner.alias);
        self.bases
            .iter()
            .chain(aliases)
            .filter(|name| name.base == *block)
            .map(Address::object_base)
            .collect()
    }

    /// The places the facts give `object` on the line of `bases` by an index
    /// whose value they know, as `r == q + i` with `i == 1` does. The other
    /// direction would search every address `q + i` a fact names.
    fn placed_by_index(bases: &[Address], object: &Address, assumptions: &PureFactContext) -> Self {
        let mut inner = Vec::new();
        for spelling in base_spellings(object, assumptions).iter().skip(1) {
            for base in same_root(bases, spelling) {
                let Some(displacement) = spelling.offset_from_base(base) else {
                    continue;
                };
                let Some((at, end)) =
                    indexed_byte_bounds(&base.with_offset(displacement), 0, assumptions)
                else {
                    continue;
                };
                if at == end {
                    let at = AddressOffset::constant(at);
                    inner.push(InnerSpelling {
                        base: base.clone(),
                        on_line: base.with_offset(AddressOffset::add(base.offset.clone(), at)),
                        alias: object.clone(),
                    });
                }
            }
        }
        Self {
            bases: bases.to_vec(),
            inner,
        }
    }

    /// Whether they put unwritten bytes of `object` in `range`, or `None` when
    /// none of them places it.
    fn put_unwritten(
        &self,
        memory: &SymbolicMemory,
        range: &MemoryRange,
        object: &Address,
        size: u32,
        assumptions: &PureFactContext,
    ) -> Option<bool> {
        if size == 0 {
            return None;
        }
        self.inner
            .iter()
            .filter_map(|inner| {
                if object.base != inner.alias.base
                    || object.object_base() != inner.alias.object_base()
                {
                    return None;
                }
                let Some(shift) = object.offset_from_base(&inner.alias) else {
                    // The range may still be compared from its other name.
                    let apart = inner.on_line == inner.base
                        && proven_apart(&inner.alias, range, object, size, assumptions);
                    return Some(!apart);
                };
                let place = inner
                    .on_line
                    .with_offset(AddressOffset::add(inner.on_line.offset.clone(), shift));
                if proven_apart(&inner.base, range, &place, size, assumptions) {
                    return Some(false);
                }
                // Only the shared bytes need writing, where they are known.
                let from_base = place.offset_from_base(&inner.base);
                let at = from_base
                    .as_ref()
                    .and_then(|at| at.as_const())
                    .zip(range.signed_constant_start())
                    .map(|(at, start)| at - start * i64::from(range.element_width()));
                let (first, bytes) = match (at, range.constant_byte_count()) {
                    (Some(at), Some(length)) => {
                        let first = (-at).clamp(0, size.into());
                        let last = (i64::from(length) - at).clamp(first, size.into());
                        (first as u32, (last - first) as u32)
                    }
                    _ => (0, size),
                };
                // A write may name them from any equal spelling.
                let from_bases = from_base.iter().flat_map(|at| {
                    self.bases.iter().map(move |base| {
                        base.with_offset(AddressOffset::add(base.offset.clone(), at.clone()))
                    })
                });
                let shared: Vec<_> = [object.clone(), place.clone()]
                    .into_iter()
                    .chain(from_bases)
                    .map(|spelling| spelling.offset_by_bytes(first))
                    .collect();
                Some(!bytes_are_written(memory, &shared, bytes, assumptions))
            })
            .reduce(|one, other| one || other)
    }
}

fn object_may_meet(
    bases: &[Address],
    range: &MemoryRange,
    object: &Address,
    size: u32,
    assumptions: &PureFactContext,
) -> bool {
    same_root(bases, object).any(|base| !proven_apart(base, range, object, size, assumptions))
}

/// The spellings that name `object`'s own pointer.
fn same_root<'a>(bases: &'a [Address], object: &Address) -> impl Iterator<Item = &'a Address> {
    bases
        .iter()
        .filter(|base| object.base == base.base && object.object_base() == base.object_base())
}

/// Whether a read of `width` bytes at `pointer` may meet an unwritten object,
/// by the address's own spelling or by what the facts say about it. One walk
/// of the objects; the facts are asked once, when an object needs them.
pub(in crate::kernel) fn read_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    authority: ReadAuthority<'_>,
    assumptions: &PureFactContext,
) -> bool {
    if authority.promises_no_value() {
        return true;
    }
    let mut read = None;
    memory.any_unwritten_object_meets(pointer, width, |object, size, by_spelling| {
        if by_spelling && object.base == pointer.base {
            return true;
        }
        let (inner, range) = read.get_or_insert_with(|| {
            let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
            let range = MemoryRange::new_with_element_width(pointer.clone(), &first, &end, width);
            let bases = base_spellings(pointer, assumptions);
            (InnerSpellings::of(bases, assumptions), range)
        });
        // An equality that places the object is asked first, and settles it:
        // the clause that permits the read may itself hold the object.
        if let Some(unwritten) = inner.put_unwritten(memory, range, object, size, assumptions) {
            return unwritten;
        }
        // What permits the read may hold none of the object, at any index.
        if !left_to_a_proof(size, by_spelling) && authority.is_apart_from(object, size, assumptions)
        {
            return false;
        }
        // Spellings are equal, so one of them past the object settles it.
        let mut placed = same_root(&inner.bases, object).peekable();
        if placed.peek().is_some() {
            return !placed.any(|base| proven_apart(base, range, object, size, assumptions));
        }
        // Contract text that names another pointer only names a value there.
        if authority.is_contract_text {
            return false;
        }
        // Missing an equality is no proof that two pointers differ, so only
        // separate storage keeps the read out. An object of unknown length
        // has no byte range to look a separation up by.
        size == SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN
            || !separate_from_object(object, size, pointer, width, assumptions)
    })
}

/// An object of unknown length whose spelling alone may meet the bytes asks
/// for a proof that they are written, as proofs of such steps supply.
fn left_to_a_proof(size: u32, by_spelling: bool) -> bool {
    size == SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN && by_spelling
}

/// The same for a range of unknown length lent to a call, by the clause that
/// covers all of it.
pub(super) fn input_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    range: &MemoryRange,
    caller: &ResourceContext,
    assumptions: &PureFactContext,
) -> bool {
    let start = range.start_pointer();
    let mut lent = None;
    memory.any_unwritten_object_meets(&start, 1, |object, size, by_spelling| {
        // The range question places the objects of the range's own pointer.
        if by_spelling && object.base == start.base {
            return false;
        }
        if left_to_a_proof(size, by_spelling) {
            return true;
        }
        let (bases, authority) = lent.get_or_insert_with(|| {
            let bases = base_spellings(range.base(), assumptions);
            // The clause may name the range by an equal pointer.
            let mut named = bases
                .iter()
                .map(|base| caller.designated_input(&range.with_base(base.clone()), assumptions));
            let authority = named.find(ReadAuthority::is_supplied);
            (bases, authority.unwrap_or(true.into()))
        });
        if authority.is_apart_from(object, size, assumptions) {
            return false;
        }
        // Spellings are equal, so one of them past the object settles it.
        !same_root(bases, object).any(|base| proven_apart(base, range, object, size, assumptions))
    })
}

/// Whether the facts leave `range` no byte.
pub(super) fn is_empty(range: &MemoryRange, assumptions: &PureFactContext) -> bool {
    let (start, end) = range.retained_bounds();
    let (start, end) = (start.operand_view(), end.operand_view());
    let order = if range.has_wide_bounds() {
        wide_index_comparison(CompareRelation::LessEqual, end, start)
    } else {
        index_comparison(CompareRelation::LessEqual, end, start)
    };
    assumptions.decide_boolean_operand(order.producer_view()) == Some(true)
}

/// The bytes from the range's base, `[first, end)`, that hold all of `range`,
/// as the facts bound its two indices. Each index is one keyed lookup.
pub(super) fn byte_bounds(
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<(i64, i64)> {
    let (start, end) = range.retained_bounds();
    let (start, end) = (start.operand_view(), end.operand_view());
    let (first, last) = if range.has_wide_bounds() {
        let known =
            |index| i64::try_from(assumptions.wide_constant_from_equalities_view(index)?).ok();
        // An unsigned index is at least zero.
        let first = known(start).unwrap_or(0);
        let last =
            known(end).or_else(|| Some(assumptions.unsigned_wide_index_interval_view(end)?.1))?;
        (first, last)
    } else {
        let bounds = |index| match assumptions.signed_constant_known_equal_view(index) {
            Some(value) => Some((value, value)),
            None => assumptions.signed_interval_view(index),
        };
        (bounds(start)?.0, bounds(end)?.1)
    };
    let width = i64::from(range.element_width());
    Some((first.checked_mul(width)?, last.checked_mul(width)?))
}

/// Whether a read of `width` bytes at `pointer` may take a padding byte no
/// one has written, by its own spelling or one the facts state equal to it.
pub(in crate::kernel) fn read_may_meet_unwritten_padding(
    memory: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    memory.has_padded_objects()
        && padded_object_spellings(memory, pointer, assumptions)
            .iter()
            .any(|spelling| memory.may_meet_unwritten_padding(spelling, width, Some(assumptions)))
}

/// Whether the clauses held together, or a stated separation, keep the whole
/// object apart from the whole read.
fn separate_from_object(
    object: &Address,
    size: u32,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    // Looked up by address: this scans no separations held.
    crate::kernel::memory_history::indexed_store_byte_separation_evidence(
        object,
        size,
        pointer,
        width,
        assumptions,
    )
    .is_some()
}

/// Whether a loop body that ends in `end` left padding unwritten that a read
/// at the loop's `head` could take: the head stands for every pass, so a read
/// after the loop would still take it. The body reopens an object under the
/// name it lends or unfolds, and the head may hold the bytes under another.
/// Only what the head owns can change, found by the object's root pointer.
pub(in crate::kernel) fn loop_body_loses_written_padding(
    head: &ExecutionState,
    end: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> bool {
    let memory = head.memory();
    let readable = |at: &Address| !read_may_meet_unwritten_padding(memory, at, 1, assumptions);
    let mut changed = end
        .padded_objects_changed_since(memory)
        .filter(|objects| objects.have_gaps());
    changed.any(|objects| {
        padded_object_spellings(memory, &objects.start, assumptions)
            .iter()
            .any(|start| {
                let ranges = || head.resources().owned_memory_ranges_from_root(start);
                let lined_up = memory.leaves_padding_of_unwritten(start, objects);
                ranges().any(|range| {
                    crate::instrumentation::record_deterministic_work(1);
                    // None of the range's own padding was readable. A
                    // range beside it may hold the same bytes as plain.
                    if lined_up
                        && memory.names_padded_objects_as(range)
                        && ranges()
                            .filter(|other| other.start_pointer() == range.start_pointer())
                            .count()
                            == 1
                    {
                        return false;
                    }
                    let gaps = range
                        .start_pointer()
                        .offset_from_base(start)
                        .and_then(|offset| offset.as_const())
                        .and_then(|offset| {
                            let bytes = range.constant_byte_count().unwrap_or(u32::MAX);
                            objects.unwritten_bytes_in(offset, bytes)
                        });
                    // Gaps that cannot be placed in the range may be its.
                    gaps.is_none_or(|mut unwritten| {
                        unwritten.any(|byte| {
                            readable(&start.with_offset(AddressOffset::add(
                                start.offset.clone(),
                                AddressOffset::constant(byte),
                            )))
                        })
                    })
                })
            })
    })
}

/// Whether a loop body that ends in `end` stored a value whose bytes Click does
/// not know over bytes the loop's `head` holds as written. As with padding, the
/// head stands for every pass, and only what it owns can change.
pub(in crate::kernel) fn loop_body_stores_unknown_bytes(
    head: &ExecutionState,
    end: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> bool {
    let memory = head.memory();
    end.unknown_values_since(memory, assumptions).any(|values| {
        padded_object_spellings(memory, &values.start, assumptions)
            .iter()
            .any(|start| {
                head.resources()
                    .owned_memory_ranges_from_root(start)
                    .any(|range| {
                        crate::instrumentation::record_deterministic_work(1);
                        let from = range.start_pointer();
                        if range
                            .constant_byte_count()
                            .is_some_and(|bytes| values.lies_in_another_field(&from, bytes))
                        {
                            return false;
                        }
                        let bytes = from
                            .offset_from_base(start)
                            .and_then(|offset| offset.as_const())
                            .and_then(|offset| {
                                let bytes = range.constant_byte_count().unwrap_or(u32::MAX);
                                values.unwritten_bytes_in(offset, bytes)
                            });
                        // Values that cannot be placed in the range may be there.
                        bytes.is_none_or(|mut bytes| {
                            bytes.any(|byte| {
                                let at = start.with_offset(AddressOffset::add(
                                    start.offset.clone(),
                                    AddressOffset::constant(byte),
                                ));
                                let byte = MemoryRange::of_access(
                                    &at,
                                    crate::kernel::AccessExtent::Bytes(1),
                                );
                                call_initialization::held_range_is_written(head, &byte, assumptions)
                            })
                        })
                    })
            })
    })
}

/// Whether the facts place a read at `pointer` in a local or heap block that
/// never had those bytes written. A pointer a call returned has a block of
/// its own, so the storage it names is found only through its other spellings.
pub(in crate::kernel) fn read_meets_unwritten_storage_through_an_alias(
    memory: &SymbolicMemory,
    written: &SymbolicMemory,
    read_point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> bool {
    let width = value_type.byte_width();
    // Bytes written through the read's own spelling are written under every
    // other one.
    if written.has_initialized_bytes_under(pointer, width, assumptions) {
        return false;
    }
    // So are those kept at the storage a store through it reaches: `q[i] = 1`
    // is kept under `a + i`. Asked only of a read about to be refused.
    let stored_through_it = || {
        let storage = assumptions.equality_graph.storage_address(pointer);
        [pointer, &storage].into_iter().any(|at| {
            written.has_initialized_bytes_under(at, width, assumptions)
                || assumptions.holds_written_cell(written, at, value_type)
        })
    };
    // `q + 2 == a + 2` places `q + 3` as well.
    let spellings = spellings_on_its_line(pointer, assumptions);
    spellings.iter().skip(1).any(|alias| {
        // An exact lookup: proving a containment here could evaluate a
        // read, which would ask this question again.
        let (skipped, length) = memory.part_in_unwritten_parameter_object(alias, width);
        let part_is_written = |name: &Address| {
            let at = name.offset_by_bytes(skipped);
            let cell_covers = |value: ProgramValue| value.byte_width() >= length;
            written.has_initialized_bytes_under(&at, length, assumptions)
                || (length < width && written.known_value(&at).is_some_and(cell_covers))
        };
        length != 0
            && memory.written_storage_may_be_uninitialized(alias, width)
            && !part_is_written(alias)
            && !(length < width && part_is_written(pointer))
            && !holds_a_stored_cell(written, alias, width)
            && !assumptions.has_memory_read_defined_evidence(written, read_point, alias, value_type)
    }) && !stored_through_it()
        && !bytes_are_shown_written(written, &spellings, width, assumptions)
}

/// Whether a store left its value at exactly this spelling, which writes the
/// bytes at an index no interval of the record can place. A cell holding what
/// a read of it gives was only observed.
fn holds_a_stored_cell(memory: &SymbolicMemory, pointer: &Address, width: u32) -> bool {
    memory.known_retained_value(pointer).is_some_and(|value| {
        value.byte_width() >= width
            && !crate::kernel::eval::retained_cell_holds_its_own_read(&value, pointer)
    })
}

/// Whether a stated equality places the cell at `pointer` in storage not known
/// to be written. The cell's own spelling is not asked about.
pub(in crate::kernel) fn cell_is_unwritten_through_an_alias(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
    beside: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> bool {
    let width = value_type.byte_width();
    bytes_are_unwritten_through_an_alias(memory, pointer, width, beside, assumptions)
        && !assumptions.has_memory_read_defined_evidence(memory, point, pointer, value_type)
}

/// The same for the `width` bytes at `pointer`, whatever `defined` facts say.
pub(in crate::kernel) fn bytes_are_unwritten_through_an_alias(
    memory: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    beside: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> bool {
    let spellings = base_spellings(pointer, assumptions);
    // Unwritten objects of the pointer's own block are placed below.
    let here = spellings.iter().skip(1).any(|alias| {
        memory.written_block_may_be_uninitialized(alias, width)
            || (alias.base != pointer.base
                && (memory.written_storage_may_be_uninitialized(alias, width)
                    || memory.may_read_uninitialized_object(alias, width)))
    }) && !bytes_are_written(memory, &spellings, width, assumptions);
    here || (pointer.base == AddressBase::ExternalArgument && {
        let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
        let range = MemoryRange::new_with_element_width(pointer.clone(), &first, &end, width);
        // One whose place an index leaves open may be here.
        range_from_may_meet_unwritten_object(memory, spellings, &range, None, beside, assumptions)
    })
}

/// Whether the bytes a read takes were written through a pointer the facts
/// make equal to its own.
pub(in crate::kernel) fn bytes_are_written_through_an_alias(
    written: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    let spellings = base_spellings(pointer, assumptions);
    spellings.len() > 1 && bytes_are_shown_written(written, &spellings, width, assumptions)
}

/// [`bytes_are_written`], or a cell held under one of the equal `starts` shows
/// it, as the record a dropped cell leaves does: no clause names a cell where
/// another name's bytes are unwritten.
fn bytes_are_shown_written(
    memory: &SymbolicMemory,
    starts: &[Address],
    bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    each_byte_is(bytes, |at, width| {
        starts.iter().any(|start| {
            let start = start.offset_by_bytes(at);
            memory.has_initialized_bytes_under(&start, width, assumptions)
                || (memory.cells.value_width_at(&start)).is_some_and(|held| held >= width)
        })
    })
}

/// Whether the record covers the bytes, as one write or as a write of each:
/// writes at an offset that is not constant are recorded apart, each under
/// whichever of the equal `starts` the program or its owner named.
pub(super) fn bytes_are_written(
    memory: &SymbolicMemory,
    starts: &[Address],
    bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    each_byte_is(bytes, |at, width| {
        starts.iter().any(|start| {
            memory.has_initialized_bytes_under(&start.offset_by_bytes(at), width, assumptions)
        })
    })
}

/// Whether `written` holds of the bytes, asked of all at once or of each.
fn each_byte_is(bytes: u32, written: impl Fn(u32, u32) -> bool) -> bool {
    written(0, bytes)
        || ((2..=call_initialization::DEFINED_EVIDENCE_ELEMENT_LIMIT).contains(&bytes)
            && (0..bytes).all(|at| written(at, 1)))
}

/// Every spelling of `base` the facts give, about the pointer itself or the
/// one it was computed from: along a chain of exact equalities, and in any
/// equality about a pointer that congruence makes equal, as two loads of one
/// cell are. Each step is an indexed lookup. Each root pointer and each class
/// is visited once, so facts that contradict each other cannot extend the
/// chain without end.
pub(in crate::kernel) fn base_spellings(
    base: &Address,
    assumptions: &PureFactContext,
) -> Vec<Address> {
    let mut spellings = vec![base.clone()];
    let mut roots = BTreeSet::from([base.object_base()]);
    let mut classes = BTreeSet::new();
    // Pointers named by a class already read: their class is that one.
    let mut classed = BTreeSet::new();
    let mut next = 0;
    while let Some(pointer) = spellings.get(next).cloned() {
        crate::instrumentation::record_deterministic_work(1);
        next += 1;
        // The pointer it was computed from, and that one at its index: only a
        // constant sets the fields of one element apart.
        let root = pointer.object_base();
        let element = match offset_stem_and_constant(&pointer.offset) {
            (Some(stem), _) => pointer.with_offset(stem.clone()),
            (None, _) => root.clone(),
        };
        let mut aliases: Vec<_> = assumptions
            .exact_pointer_aliases(&pointer)
            .cloned()
            .collect();
        for line in std::iter::once(&root).chain((element != root).then_some(&element)) {
            let Some(displacement) = pointer.offset_from_base(line) else {
                continue;
            };
            let mut equals: Vec<_> = assumptions.exact_pointer_aliases(line).cloned().collect();
            if !classed.contains(line) {
                let stated = assumptions.stated_pointers_in_new_class(line, &mut classes);
                classed.extend(stated.iter().cloned());
                equals.extend(stated);
            }
            aliases.extend(equals.into_iter().map(|alias| {
                let offset = AddressOffset::add(alias.offset.clone(), displacement.clone());
                alias.with_offset(offset)
            }));
        }
        for alias in aliases {
            if roots.insert(alias.object_base()) {
                spellings.push(alias);
            }
        }
    }
    spellings
}

/// Every name the facts give an address in the padded objects of `memory`,
/// those the memory itself holds them under included.
pub(in crate::kernel) fn padded_object_spellings(
    memory: &SymbolicMemory,
    address: &Address,
    assumptions: &PureFactContext,
) -> Vec<Address> {
    let objects = &memory.heap.padded_objects;
    assumptions.equality_graph.file_padded_starts(objects);
    base_spellings(address, assumptions)
}

/// `base_spellings`, and the pointer as spelled from any pointer a constant
/// away that the facts state equal to another.
pub(super) fn spellings_on_its_line(
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Vec<Address> {
    let mut spelled = InnerSpellings::of(base_spellings(pointer, assumptions), assumptions);
    let through_inner = spelled.inner.iter().filter_map(|inner| {
        let displacement = inner.base.offset_from_base(&inner.on_line)?;
        Some(
            inner
                .alias
                .with_offset(AddressOffset::add(inner.alias.offset.clone(), displacement)),
        )
    });
    spelled.bases.extend(through_inner.collect::<Vec<_>>());
    spelled.bases
}

/// The names equalities give the bytes at `pointer` by an index, as
/// `x == p + j` does for those at `p + 4`: a pointer each, and the least and
/// greatest distance in bytes from it to them, as the facts bound the index.
/// Each root pointer is visited once, and what is stated by an index from it.
pub(in crate::kernel) fn spellings_by_index(
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Vec<(Address, i64, i64)> {
    if !assumptions.states_equality_by_index() {
        return Vec::new();
    }
    let mut roots = BTreeSet::new();
    let mut names: Vec<_> = spellings_on_its_line(pointer, assumptions)
        .into_iter()
        .filter(|name| roots.insert(name.object_base()))
        .map(|name| (name, 0i64, 0i64))
        .collect();
    let own = names.len();
    let mut next = 0;
    while let Some((name, low, high)) = names.get(next).cloned() {
        crate::instrumentation::record_deterministic_work(1);
        next += 1;
        let root = name.object_base();
        for stated in assumptions.pointers_stated_by_index_from(&root) {
            // How far the bytes may lie from the address the equality names.
            let known = name.offset_from_base(&stated).and_then(|at| at.as_const());
            let distance = known.map(|at| (at, at)).or_else(|| {
                let bounds =
                    |of: &Address| byte_offset_bounds(&of.offset_from_base(&root)?, assumptions);
                let ((first, last), (from, to)) = (bounds(&name)?, bounds(&stated)?);
                Some((first.checked_sub(to)?, last.checked_sub(from)?))
            });
            let (first, last) = distance.unwrap_or((i64::MIN, i64::MAX));
            for alias in spellings_on_its_line(&stated, assumptions) {
                if roots.insert(alias.object_base()) {
                    names.push((alias, low.saturating_add(first), high.saturating_add(last)));
                }
            }
        }
    }
    names.split_off(own)
}

/// Whether the facts place all of `range` before the address `at`.
pub(super) fn ends_before(
    range: &MemoryRange,
    at: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let unbounded = SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN;
    same_root(&base_spellings(range.base(), assumptions), at)
        .any(|base| proven_apart(base, range, at, unbounded, assumptions))
}

/// Whether an access of `width` bytes at `pointer` stays inside `range`, whose
/// two ends are constants, by the bounds the facts give its index: `z[k]` with
/// `k <= 7` in the eight bytes at `p`, where `z == p`.
pub(in crate::kernel) fn constant_range_holds_access(
    range: &MemoryRange,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    let bytes = |index: Option<i64>| index?.checked_mul(i64::from(range.element_width()));
    let (Some(first), Some(end)) = (
        bytes(range.signed_constant_start()),
        bytes(range.signed_constant_end()),
    ) else {
        return false;
    };
    let base = range.base();
    same_root(&base_spellings(pointer, assumptions), base).any(|name| {
        name.offset_from_base(base)
            .and_then(|at| indexed_byte_bounds(&base.with_offset(at), 0, assumptions))
            .is_some_and(|(low, high)| {
                first <= low
                    && high
                        .checked_add(i64::from(width))
                        .is_some_and(|last| last <= end)
            })
    })
}

/// Whether the facts place all of `range` before `object` or after it.
fn proven_apart(
    base: &Address,
    range: &MemoryRange,
    object: &Address,
    size: u32,
    assumptions: &PureFactContext,
) -> bool {
    let width = range.element_width();
    let delta = object
        .offset_from_base(base)
        .and_then(|delta| delta.as_const());
    if let (Some(object_start), Some(first), Some(last)) = (
        delta,
        range.signed_constant_start(),
        range.signed_constant_end(),
    ) {
        let bytes = |index: i64| index.checked_mul(i64::from(width));
        return bytes(last).is_some_and(|last| last <= object_start)
            || size != SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN
                && bytes(first)
                    .is_some_and(|first| object_start.saturating_add(i64::from(size)) <= first);
    }
    if let (Some(first), Some(last)) = (range.signed_constant_start(), range.signed_constant_end())
    {
        let bounded = size != SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN;
        let bounds = |from: &Address, to: &Address| {
            let displacement = to.offset_from_base(from)?;
            indexed_byte_bounds(&from.with_offset(displacement), 0, assumptions)
        };
        let at = |bound: i64, index: i64| bound.checked_add(index.checked_mul(i64::from(width))?);
        // `z + k` with `k <= 1`, asked by the bounds the facts give its index.
        if let Some((low, high)) = bounds(object, base)
            && (at(high, last).is_some_and(|end| end <= 0)
                || bounded && at(low, first).is_some_and(|start| start >= i64::from(size)))
        {
            return true;
        }
        // The same from the range's side: the object at `z + k` beside `z[0..3]`.
        if let Some((low, high)) = bounds(base, object)
            && (at(0, last).is_some_and(|end| end <= low)
                || bounded
                    && high
                        .checked_add(i64::from(size))
                        .zip(at(0, first))
                        .is_some_and(|(end, start)| end <= start))
        {
            return true;
        }
    }
    let holds = |order: StoredConditionTerm| {
        assumptions.decide_boolean_operand(order.producer_view()) == Some(true)
    };
    if range.has_wide_bounds() {
        // Placed only from its own base: no 32-bit reading of a displacement
        // takes part.
        let (first, end) = range.retained_bounds();
        let object_end = delta
            .filter(|_| size != SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN && width != 0)
            .map(|at| at.saturating_add(i64::from(size)).max(0).unsigned_abs());
        if object_end.is_some_and(|object_end| {
            let elements = SharedMachineIntegerTerm::literal(
                MachineIntegerType::UInt64,
                u128::from(object_end.div_ceil(u64::from(width))),
            );
            holds(wide_index_comparison(
                CompareRelation::LessEqual,
                elements.operand_view(),
                first.operand_view(),
            ))
        }) {
            return true;
        }
        let start = object.shared_wide_element_index_from_base(base, width);
        return start.is_some_and(|start| {
            let end = end.operand_view();
            holds(wide_index_comparison(
                CompareRelation::LessEqual,
                end,
                start.operand_view(),
            ))
        });
    }
    let root = base.object_base();
    let index = |at: &Address| at.shared_element_index_from_base_with_width(&root, width);
    let (Some(base), Some(start)) = (index(base), index(object)) else {
        return false;
    };
    let shifted = |index: &SharedMachineIntegerTerm, bounds: [MachineOperandView<'_>; 2]| {
        exact_shifted_range(index.operand_view(), bounds, assumptions)
    };
    let at_most = |left: &SharedMachineIntegerTerm, right: &SharedMachineIntegerTerm| {
        let (left, right) = (left.operand_view(), right.operand_view());
        holds(index_comparison(CompareRelation::LessEqual, left, right))
    };
    let Some([first, end]) = shifted(&base, [range.start_operand(), range.end_operand()]) else {
        return false;
    };
    if at_most(&end, &start) {
        return true;
    }
    // An object of unknown length runs to the end of its block.
    if size == SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN || width == 0 {
        return false;
    }
    let length = u128::from(size.div_ceil(width));
    let [zero, length] = [0, length]
        .map(|value| SharedMachineIntegerTerm::literal(MachineIntegerType::Int32, value));
    shifted(&start, [zero.operand_view(), length.operand_view()])
        .is_some_and(|[_, end]| at_most(&end, &first))
}
