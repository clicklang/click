# Byte representation

This page is the design record for how Click relates an object's bytes to
its typed cells: what a representation copy establishes, what a one-byte
access reads and writes, and which reinterpretations stay refused. The public
summary is in [Memory model](../concepts/memory-model.md#byte-view-of-integer-cells);
the verified demonstration is
[`examples/byte-representation/`](https://github.com/clicklang/click/blob/master/examples/byte-representation/README.md).

## Selected profile

Every rule below is stated for one profile. The C is GNU C11 under the default
kernel target: x86-64 Linux, LP64, eight-bit bytes, little-endian. The target
is selected by the sidecar (`target "..."`), and with no declaration the
default applies; there is no separate compiler import record for this
profile. Layout comes from the struct declaration under that target, so
`struct record { unsigned int tag; int *target; }` has `tag` at offset 0,
four padding bytes, `target` at offset 8, and size 16. Nothing in a proof
names an offset.

The C [string interface](https://github.com/clicklang/click/blob/master/library/c/string.interface.click)
uses a representation equality for typed copies and a separate numeric
postcondition for byte clients.

```text
extern uint8* memcpy(uint8 destination[], const uint8 source[], uint64 bytes) {
    views uninitialized(source[0..bytes]);
    consumes uninitialized(destination[0..bytes]);
    produces uninitialized(destination[0..bytes]);
    ensures result == destination;
    ensures representation(destination[0..bytes]) == old(representation(source[0..bytes]));
    ensures bytes::equal(destination, 0u64, old(source), 0u64, bytes);
}
```

The caller lends the source from a view or ownership. Its raw view
allows transferring bytes, including unwritten padding. A C read still
requires initialization. The call takes the destination and gives it back, and
what a contract takes and what it views are disjoint, so an overlapping copy is refused when the call
lends its ranges (`mdtests/byte_representation_overlapping_copy_rejected.md`).

The contract is a trusted specification of the client's view of `memcpy`,
not a proof of libc. Every sidecar that calls it reports
`assumptions: <caller> -> C library: memcpy`. The standard library is part of
the verifier executable, so it is part of the executable identity that
incremental baselines compare (see [Testing](testing.md)).

## Cells, not bytes

Memory holds typed cells keyed by block and offset. A store of an
`unsigned int` records one four-byte integer cell, not four bytes. Four
things stay separate:

- **Storage lifetime.** A block is live from its allocation until `free` or
  scope exit. A pointer's value does not extend it.
- **Initialized representation.** Only a stored, copied, or `calloc`-zeroed
  cell is initialized. Fresh `malloc` bytes and padding have no cell.
- **Typed load validity.** A load of type `T` reads a cell only when the cell
  holds a `T` value of the load's width, or, for a one-byte load, through the
  byte view below, or when `T` is a character type and the cell is a
  one-byte cell of the other character type (see
  [Character reads](#character-reads-of-one-byte-cells)). Anything else is refused as a load that does not fit the
  cell's value.
- **Access permission.** `owns` or `views` authority over the range, the
  object resource a successful `malloc` produces, or a function's implicit
  access to its own locals, checked independently of the three facts above.

## Snapshots and copies

`Representation` is an opaque logical type. The primitive
`representation(p, lo, hi)`, also written `representation(p[lo..hi])`,
observes the selected version of the array. It constructs no numeric byte
reads. Ordinary equality supports symmetry, substitution, and transitivity
in `have`, postconditions, and invariants. A call publishes its
postconditions as usual. The body of a wrapper can use a call's equality
exactly as it uses any other fact. See
[the wrapper](https://github.com/clicklang/click/blob/master/mdtests/representation_wrapper.md),
[intermediate facts](https://github.com/clicklang/click/blob/master/mdtests/representation_facts.md),
[a pair of calls](https://github.com/clicklang/click/blob/master/mdtests/representation_chain.md)
and [the no-op control](https://github.com/clicklang/click/blob/master/mdtests/representation_noop.md).

The equality is a fact like any other. No rule recognizes `memcpy`, or the
shape of its contract: [any function](https://github.com/clicklang/click/blob/master/mdtests/any_function_can_copy_bytes_like_memcpy.md)
with these clauses gives its caller the same facts, and a proof uses them the
same way.

### Reading what a copy left

A snapshot records, for each byte, the fragment of a stored value it holds and
whether it was written. The laws in `click::bytes` read both from it:

- `decode_signed`, `decode_unsigned` and `decode_pointer` say that the typed
  value at an address is `bytes::decode<T>` of the bytes there, and that it is
  `defined` exactly when `bytes::written<T>` holds of them.
- `defined_signed` and `defined_unsigned` say that an integer is `defined`
  exactly when each of its bytes is. `defined_pointer` has one direction only:
  a written pointer has written bytes, and written bytes do not make a pointer.
- `representation_part` takes the bytes of a member or element out of a
  larger copy.
- `copied_byte` and `copied_bytes` say that bytes copied from written ones are
  written.

To read a copied `int`, apply the law to the source before the call and to the
destination after it, and state that each is `defined`:

```text
apply(bytes::decode_signed(&x));
have defined((&x)[0]) by { close(); }
step();
apply(bytes::decode_signed(&y));
have defined((&y)[0]) by { close(); }
```

The two snapshots are equal, so the values are, and so is what was written.
`close()` applies them for one value at a constant position. For
`defined(b.value)` or `b.value == v` it finds a fact
`representation(b, 0, n) == representation(a, 0, n)`, proves the same of the
value in `a`, and writes the laws, so a proof can leave them out
([`close_follows_a_copied_value_to_its_source.md`](https://github.com/clicklang/click/blob/master/mdtests/close_follows_a_copied_value_to_its_source.md)).
The equality may come from any call or clause. The proof names the laws for:

- a range, or a position that is not constant;
- a pointer's value (its `defined` is found), a promoted value such as
  `b.tag as int32`, and the types below that have no law;
- a value the block's other bytes were written around after the copy;
- a local copied into whole and then read, and a struct the function returns
  initialized: state `have defined(...) by { close(); }` for the local or for
  each field, since neither check asks `close()`.

The scalar, struct, byte range and borrowed cases with the laws written out are in
[the regression for any function](https://github.com/clicklang/click/blob/master/mdtests/any_function_can_copy_bytes_like_memcpy.md),
and [the members of a struct](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_the_members_of_a_copied_struct.md)
have their own.

What the laws do not give stays refused:

- a member the copy [covers in part](https://github.com/clicklang/click/blob/master/mdtests/byte_representation_partial_copy_frontier.md)
  or [not at all](https://github.com/clicklang/click/blob/master/mdtests/byte_representation_incomplete_copy_rejected.md);
- [padding](https://github.com/clicklang/click/blob/master/mdtests/a_padding_byte_copied_by_any_function_is_not_shown_written.md)
  the source never had written, which a view of the struct does
  [not promise](https://github.com/clicklang/click/blob/master/mdtests/memcpy_of_a_viewed_struct_does_not_initialize_its_padding.md);
- a source [never written](https://github.com/clicklang/click/blob/master/mdtests/an_unwritten_source_copied_by_any_function_is_not_read.md);
- a bit-field in a byte whose other bits were
  [never written](https://github.com/clicklang/click/blob/master/mdtests/c_bit_field_memcpy_partial.md), since a snapshot has one
  record for each byte. Assigning the struct copies the written bits;
- a floating-point value, for which there is no law. A `_Bool` has none either:
  a proof shows that its byte is written and is
  [0 or 1](https://github.com/clicklang/click/blob/master/mdtests/a_bool_read_after_a_copy_of_a_good_byte.md).

### Unwritten bytes

A call that takes and returns `uninitialized(d[0..n])` promises nothing about
whether the bytes are written, so the caller holds them unwritten. Only a fact
shows otherwise: a store, `ensures defined(...)`, or the laws above. A
[weaker summary](https://github.com/clicklang/click/blob/master/mdtests/representation_weakened_output.md) with no equality leaves
the caller nothing to use.

A contract with `owns uninitialized(d[0..n])` promises instead that written bytes
stay written, unless it also borrows a `views uninitialized` source. Then it may
have copied unwritten bytes over them, and the caller holds that output
unwritten too. At proof entry the verifier binds this permission to the exact
output ranges, so it does not reach
[an initialized region beside one](https://github.com/clicklang/click/blob/master/mdtests/representation_output_extent.md).

A function that borrows a range as written has to return it written. A fact that
the bytes are `defined` shows that at the exit, for a range of any length.

### Copies a contract states

One step does look at the equalities in a contract. A comparison of two
pointers has to refuse a pointer whose block was freed, also when it was copied
into the cell it is read from. `compile_stated_copies` in
`src/kernel/primitives/contracts.rs` lists each postcondition that equates a
current snapshot with an entry one, for any function. Where the arguments place
both at constant offsets, the search for the values a pointer may hold goes on
at the source
([regression](https://github.com/clicklang/click/blob/master/mdtests/a_pointer_copied_by_any_function_is_not_compared_after_the_free.md)).
It can only refuse a comparison. It gives no value, and shows nothing written.

### Handwritten byte loops

A plain `views s[0..n]` guarantees initialization of the entire source,
including any padding. A caller can supply a live pointer cell without
exposing numeric values for its individual bytes. A raw view alone cannot
justify the loads in a byte loop, even through another call.

The [forward loop](https://github.com/clicklang/click/blob/master/mdtests/representation_loop.md)
maintains a copied prefix. The
[backward loop](https://github.com/clicklang/click/blob/master/mdtests/representation_loop_backwards.md)
maintains a copied suffix. Both use the ordinary loop proof obligations.
`bytes::representation_empty`, `bytes::representation_slice` and
`bytes::representation_join` are trusted laws of finite sequences.
They operate on snapshots at the supplied array versions and compare
ordered ranges. A single checked unsigned-byte assignment transports
one fragment. A private local can retain a loaded fragment until reassigned.
A numeric calculation, even XOR with zero, has no such rule. The
[C model differences](../concepts/c-model-differences.md) describe the
limits of this choice.

### The contract's own checks

An out-of-bounds copy
(`mdtests/byte_representation_out_of_bounds_copy_rejected.md`) fails its
preconditions, and an overlapping one
(`mdtests/byte_representation_overlapping_copy_rejected.md`) cannot lend
its source as a view while giving up the overlapping destination. A destination
held only by a `views` clause
(`mdtests/byte_representation_readonly_copy_rejected.md`) or lent to a live
reader (`mdtests/byte_representation_borrowed_destination_rejected.md`, a
modeled-pthread worker viewing heap bytes, with the after-join control
`mdtests/byte_representation_borrowed_destination_after_join.md`) fails
`consumes uninitialized(destination[0..bytes])`. A borrow escrows the owner's write
authority, as described in [Stable views](stable-views.md). A `static const`
destination never reaches the call: the C frontend refuses discarding its `const`
qualification (`mdtests/byte_representation_const_destination_rejected.md`).

C11 6.5p6 also gives storage with no declared type the effective type of what
was copied into it. The call does not record one, so it does not rule out a
later access at another type. See `design/effective-types.md`.

## The byte view of integer cells

A one-byte C access at a constant offset inside a wider integer cell of the
same block reads or writes the cell's little-endian representation. Byte
`k` of integer value `v` is `(v >> 8k) & 0xFF` (`src/kernel/eval/byte_view.rs`).
The byte order is a kernel value (`ByteOrder`) installed from the selected
target. With any other order, or none, there is no view.

- A one-byte load reads that byte: an `unsigned char` load reads it as is
  (`mdtests/byte_representation_buffer_byte_read.md`), and a `signed char`
  load sign-extends a constant byte and refuses a symbolic one
  (`signed_byte_loads_sign_extend_a_constant_byte_and_refuse_a_symbolic_one`
  in `src/kernel/tests/byte_view_tests.rs`).
- A one-byte store updates the containing cell in place,
  `(v & ~(0xFF << 8k)) | (b << 8k)`. It keeps the cell's type and address and
  adds no separate byte cell. A signed 16- or 64-bit cell is updated only when
  both values are constants; otherwise the store forgets the cell
  (`mdtests/byte_representation_byte_mutation.md` proves the changed
  observation).

What stays opaque:

- **Pointer cells.** A pointer's bytes have no view. A one-byte read is
  refused (`mdtests/byte_representation_pointer_bytes_refused.md`), and a
  one-byte write forgets the pointer rather than editing it
  (`mdtests/byte_representation_pointer_byte_write_refused.md`).
- **Float and `_Bool` cells** have no view either.
- **Assembling bytes outside declared uint32 storage.** Untyped allocations,
  arrays, wider integers and other scalar kinds do not acquire a wider typed
  value from separate byte cells.
- **Specification loads** read a state's cells without the byte view; the
  view applies to C execution only.

## Initializing a declared uint32 through bytes

A complete automatic scalar declaration retains its type independently of
the initialized cells. Under the selected little-endian target, a character
store that completes all four bytes of a declared `unsigned int` object
reconstructs its uint32 value as the masked bytes shifted by 0, 8, 16 and 24
bits. The bytes may be written in any order, including through a helper's
character pointer. Signed character values contribute their low eight bits.

The resulting uint32 cell replaces the byte cells through the ordinary
checked store transition. Existing typed and byte observations then read
the same representation; there is no additional specification byte view.
This normalization grants no permission, lifetime or allocation identity.
Its declaration lookup and four exact cell queries touch no unrelated memory.

A partial representation stays uninitialized. Allocation size or a requested
load type cannot select a uint32 object: untyped blocks, byte arrays, heap
storage, record fields and other scalar declarations remain outside this
initial profile. Pointers, floating-point values and padding remain opaque.
Unknown byte values remain unknown; no missing byte is guessed or zero-filled.
The declaration metadata survives value forgetting, but reconstruction still
requires the current byte values, so stale typed observations cannot return.

`mdtests/byte_representation_initializes_declared_uint32.md` covers a previously
uninitialized scalar filled through a concrete helper; its partial-write
counterpart refuses the typed read. `byte_view_tests` also checks out-of-order
and signed byte stores, symbolic masking, later byte updates, profile refusals
and deterministic work beside unrelated memory.

A modular output contract uses the existing `consumes uninitialized(p[0..4])`
and `produces p[0..4]` transfer. Its body must write every byte; ownership and
value postconditions alone do not initialize storage. When the selected output
clause returns all four bytes initialized, the shared call transition supplies
an equation between the declared uint32 observation and its four little-endian
unsigned byte reads at that state. The equation keeps load terms unchanged
and adds no initialization or authority of its own. Four byte postconditions
can then establish the exact word without inlining the callee.

The rule runs only for an explicit complete four-byte output clause with byte
stride, no partial value runs, the declared uint32 layout and an installed
little-endian target. It selects the declaration and five read identities
(one word, four bytes), with no fact search or unrelated memory scan. Ordinary
scalar reads produce no extra byte facts and retain their shared expression
roots. Other scalar types, layouts, untyped storage and ended objects stay
outside this rule.

`pinned_std_byte_modular_output_initializes_uint32_offline` retains the C++
`p[i]` stores and the caller's `reinterpret_cast<std::byte*>(&obj)`. It checks
the modular contract and exact `0x12345678` result, including proof replay and
missing-byte, permission and stale-word controls. Existing artifact controls
check authenticated `std::byte` declarations independently.

The writable-span witness in `tests/fixtures/cpp-byte-output/span.cpp` uses
that same transfer through a copied `std::span<std::byte>`. A produced range
can name a loaded descriptor pointer instead of the declared object's address.
After transfer checking establishes authority and bounds, initialization uses
the selected address class's unique concrete storage anchor. The representation
rule then selects the original uint32 declaration. Empty external-footprint
checking uses the same indexed anchor to recognize writes to function-local
storage; external storage still needs its declared footprint. Neither lookup
walks the alias class or changes a lowered term from facts.

## Typed and byte views never contradict

Memory keeps one description of any byte. A one-byte store either rewrites
the containing integer cell or forgets it. Every C store first removes the
cells that may overlap the written range (`without_possible_aliasing_cells`)
and then records one cell. A call forgets the cells of the range it was given
and plants none. No path leaves a
typed cell and a byte cell describing the same storage with different
values, and no byte write can leave an old scalar value provable.

## Character reads of one-byte cells

C11 6.5p7 lets any character type read an object's bytes. A signed and
an unsigned read of one byte share a load and have distinct kinds.
The equality graph relates them by a sign cast. An `unsigned char` load
of a `signed char` cell holding `t` reads `t mod 256`. A `signed char` load
of an `unsigned char` cell holding `u` reads the two's-complement value
of its eight bits. `ProgramType::read_cell` and `LoadKind::read_cell`
apply this rule to stored values. It lets a
user-space C string, whose plain `char` is signed, be read as `uint8` bytes by
`strlen` and the C-string predicates
(`mdtests/c_builtin_string_header_declares_strlen.md`,
`mdtests/a_signed_read_of_a_byte_follows_from_its_unsigned_read.md`).
Nothing wider than one byte, and no pointer, float, or `_Bool` cell, gains a
view this way.

Constant facts cross the conversion in both directions. Forward, a known
byte `u == c` folds `int8(u)` to its two's-complement value wherever a term's
constant is computed from its operands, including the constant classes a
call's guarantee is normalized with. Backward, the conversion is a bijection
from `0..255` onto `-128..127` and a `UInt8` load holds one zero-extended
byte, so `int8(u) == k` with `k` in `-128..127` means `u == k mod 256`. Three
places use that one rule: the constant classes (`constant_classes.rs`) settle
the byte when its signed read's class is settled, a byte-read equality with a
constant is decided from that class, and a checked `rewrite` by
`int8(u) == k` substitutes `u` by `k mod 256`, which also rewrites every
related signed read through the sign cast. Smart closure and its
expansion therefore cite the same written premise
(`mdtests/userspace_signed_char_fact_decides_the_unsigned_byte.md`,
`mdtests/userspace_unsigned_byte_fact_crosses_a_signed_char_call.md`). A `k`
outside `-128..127` is the conversion of no byte and is never turned into a
byte equality. The inverse applies only to a byte load operand, and only to
constants: an order fact on the signed read (`s[0] < 0`) does not yet bound
the unsigned read.

Frozen execution also decides `int8(u) == k` from an exact `u == c` fact
by looking up the unsigned byte load's constant-equality bucket and folding
its signed conversion. This records the original unsigned equality as the
premise without changing exact fact membership. Both comparison branches,
symbolic C-string indices, and independently checked expansion are covered by
`mdtests/known_byte_decides_signed_char_comparison*.md` and
`known_unsigned_byte_decides_signed_comparison_in_all_proof_modes`.

## Reinterpretation stays refused

A typed read of copied bytes is `defined` only as the laws show it, and
`bytes::written<T>` at one type gives nothing at another:

- integer bytes copied onto a pointer field are not a pointer: nothing shows
  the field `defined`, so its load is refused
  (`mdtests/byte_representation_integer_bytes_as_pointer_refused.md`);
- pointer bytes copied onto an integer field are written, since the pointer's
  bytes are, so the integer may be read. Nothing says which number they make
  (`mdtests/byte_representation_pointer_bytes_as_integer_refused.md`).

No pointer origin is guessed from an integer, and no address is invented for a
pointer.

## Allocation identity versus authority and lifetime

A copied pointer keeps its allocation identity, and nothing else:

- **Authority.** Loading through the restored pointer needs a resource for the
  pointee, exactly as loading through the original would.
  `examples/byte-representation`'s `g` (`rep_copy_symbolic.c`) proves the
  load with the caller's `views p[0..1]`, and
  `mdtests/byte_representation_restored_pointer_needs_authority.md` refuses
  the same load without it, naming `p` because identity was preserved.
- **Lifetime.** Restoring a representation does not restore a freed
  allocation. `mdtests/byte_representation_use_after_free_rejected.md` frees
  the pointee and refuses `*dst->target` as an invalid access.
  `mdtests/byte_representation_freed_pointer_compare_rejected.md` refuses
  even `dst->target == pointee` after the free, because both values are
  indeterminate (C11 6.2.4p2); the same comparison before the free verifies
  (`mdtests/byte_representation_compare_before_free.md`).
- **Heap authority.** Resource normalization never merges `allocation` tokens
  for blocks it proves distinct, so the several live heap authorities of a
  round trip stay unique through copies and frees
  (`mdtests/ext_memcpy_allocation_authority.md`).

## Padding

Padding nobody stored to is unwritten, and a copy says it is as it was in the
source, so a byte read of a copied padding byte is refused as uninitialized
(`mdtests/byte_representation_padding_byte_unobservable.md`). Padding under a
clause such as `views *s` starts unwritten, and a copy of it over written bytes
leaves them unwritten
(`mdtests/memcpy_carries_unwritten_padding_into_a_written_buffer.md`).
A copy into bytes the caller gets back initialized is refused
(`mdtests/memcpy_of_a_viewed_struct_does_not_fill_a_byte_buffer.md`). C11 leaves
their values unspecified; Click assigns none. Equality of a record's fields
never implies equality of its bytes, and no proof in the demo claims
whole-struct byte equality.

## Bounded lookup and scaling

Applying a law builds one read and one snapshot from its arguments, and reads
no other cell or fact. The copies a contract states are indexed once, when the
contract is built, and placed at a call by evaluating their own bounds. The byte
view's containing cell is found with a query over the at most seven constant
offsets below the access (`containing_integer_cell`). None of these scans memory,
other blocks, or old states. The regressions measure deterministic work at four
or more sizes, under the [efficiency contract](verification-efficiency.md):

- `src/scaling_tests/kernel/tests/byte_view_tests.rs`:
  `containing_cell_lookup_work_is_independent_of_unrelated_cells` and
  `declared_word_read_representation_ignores_unrelated_memory`;
- `representation_prefix_step` in the surface scaling tests varies the
  prefix length from 8 to 512 for a successful copy through a temporary,
  a constant store and an XOR with zero. Each proof checks one symbolic iteration.
- `src/scaling_tests/surface/tests/scaling_tests.rs` (all nightly): the frozen round trip
  with the marginal work of one extra copy beside 2, 4, 8, and 16 unrelated
  live allocations
  (`roundtrip_extra_copy_stays_nearly_flat_beside_unrelated_allocations`),
  and the expanded round trip beside 1, 2, 4, and 7
  (`expanded_roundtrip_extra_copy_is_logarithmic_beside_unrelated_allocations`,
  `expanded_roundtrip_work_per_source_byte_is_logarithmic`).

## Outside the milestone

- Union type punning beyond the existing typed union overlay, and general
  effective-type changes.
- Reconstructing pointers from integers or integers from pointers, and byte
  assembly beyond the declared automatic uint32 initialization profile.
- Big-endian and other targets: the byte view exists only under an
  installed little-endian order, and there is no target matrix.
- Byte-layout reallocation: `realloc` copies initialized cells between
  blocks, but no rule changes a block's layout through its bytes.
- Reconstructing a pointer from separate byte stores.
- Laws for floating-point values, bit-fields in partly written bytes
  and whole struct values in a snapshot.
