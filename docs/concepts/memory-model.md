# Memory model

This page describes how Click models C memory: blocks and pointers, the byte
view of integer cells, heap lifetimes, argument aliasing, viewable ranges, old
memory, write footprints, stack memory, and Click array refs.

The memory model is central to Click. Many proof failures are aliasing or frame
failures, not arithmetic failures.
See [C model differences](c-model-differences.md) for pointer copies and
comparisons on GCC and Clang.

## Version points

A program point names where on a proof path an expression is evaluated; a
version point is the point a read is lowered to for one cell. The two, and
recorded symbolic states and memory states, are defined in
[Program points](../reference/program-points.md#points-and-versions).
This section describes how execution selects a read's version point.

For an ordinary 8-, 16-, 32-, 64-, or 128-bit integer read at a fixed byte
offset in an automatic object, a lookup by object, byte offset, and width can
select a compatible write on the current execution path. A disjoint store
preserves the entry, including a store to a sibling field in the same object.
An overlapping store ends the previous version. The read retains the write's
point, and its value equation comes from the recorded store. A store's fact
claims nothing by itself: it carries the store's record, including that
equation (the written cell, read at the store's point, is the stored value),
which a reader registers when it needs it. Assuming the equation with every
path context would walk the stored value at each publication. Which cells a
store wrote is read from the memory history, not from its fact. When execution
records a batch of effects at one point, the endpoint indexes the surviving
stores by cell. Earlier disjoint versions remain available. An unclassified
effect clears the accumulated entries, and a disconnected log cannot carry
versions. A state with staged steps has no point and is never read.
At a branch join, the index keeps a version when every arm carries the same
recorded write. A second write of an equal value still has its own version.
The join compares the changed branches of the persistent index. A checked call
or loop footprint names the objects that can be written. The index drops
entries for those objects and keeps entries for other, structurally disjoint
objects. A footprint that may alias any automatic object clears the index.

The arbitrary-iteration memory view is installed at a loop-head point.
Replacing a modified local there retires its prior indexed version. A new
indexed write comes from an execution store. The point after the loop keeps
the indexed versions common to every checked exit.
Signed and unsigned 64-bit reads share a version of the same 64 bits.
Signed and unsigned 128-bit reads retain their distinct load kinds. At 8,
16, 32 and 128 bits the equality graph relates the two reads of one cell at
one read key by the sign cast.
The same index serves ordinary Boolean and complete typed pointer reads of
automatic objects. A Boolean read denotes the logical value of its cell. A symbolic Boolean
read can use its certified observation point when there is no indexed write.
An object-pointer read names its address, provenance and bounds owner by
the same read, and the recorded store can supply its complete typed value.
A function-pointer read has its declared callback signature and the store
can supply the call target. Floating-point lowering still uses its existing
rule that preserves stored bits, including signed zeros and NaNs. The
typed evaluator can name a new symbolic float read by the point where
the read is taken when that point has a certified view. Float resource cells
and their named runs can use the certified point where they were observed.
An explicit `exact(place)` of a float cell names its bits at the selected
program point. A symbolic index into a copied run uses the same displacement
within the captured source range and retains its recorded read version when
available. A checked scalar-array copy captures unknown source slots at the
point before the copy. A checked aggregate assignment from caller storage
into a local uses that source point for compact `uint32` array fields and
to name uncached scalar fields when the appropriate typed store, entry
version, or float read point is available. A copied object pointer field can
retain its complete typed store, including the stored provenance and bounds.
The same source selectors apply to uncached integer and object pointer union
members when the copy has a recorded caller source.
A verified call also retains that source point when it copies caller storage
into a fresh by-value parameter for the callee's contract.

`exact(place)` keys the read by the selected program point when one is
available. Raising uses `exact` at that point, even if another point has
equal memory. Ordinary reads continue to select the version of the place.
For indexed parameter and heap addresses, byte displacements from one
symbolic origin can be compared directly. A write with a different origin
retires that storage bucket. Parameter bases share one bucket because
different parameters can alias. A freshly allocated heap object has its
own bucket. Unclassified writes retire all buckets. Logical reads, resource
expressions, and nonvolatile C loads can name a caller-supplied pointer cell
at its verified function-entry point when the recorded effects preserve
that cell. Its address, provenance, and bounds owner share that read identity.
The same entry index names caller-supplied signed and unsigned 16-bit cells
in logical reads, resource expressions, and nonvolatile C loads. An integer
read through a pointer loaded at entry can use that entry version when the
pointer's own read names that entry and the recorded effects leave caller
storage unchanged.

When a checked call initializes a whole integer local with an unknown value,
Click and C name a matching typed read by the call's recorded output point.
An effect that can write the local retires that version.

A block that a call creates to return, the block of an `allocates` result or
the object holding a struct returned by value, begins at that call's effect
point. A read of it is named there or later, never at a point before the block
existed. Every pointer value held at an earlier point excludes the caller's
later locals, and two blocks created by different calls need not hold equal
values at one reused address, so an earlier name would claim both
(`mdtests/a_returned_structs_pointer_field_is_read_after_the_call.md`).

A call whose contract states its result as the entry value of a place a
parameter points at, `ensures result == old(*o)`, returns the caller's own
load of `*o` at the call: the result is the value the caller already holds
facts about, not a fresh one the ensure equates with it, so a branch on it is
decided as a branch on that value would be. Only that shape in the contract's
text binds the result
(`mdtests/a_call_stating_its_result_as_an_entry_value_returns_the_callers_load.md`).

An integer read of static storage uses the function-entry version when the
whole-object index shows that the object is unchanged. This includes reads
of array elements at symbolic indices. For fixed-offset reads, the index
also retains the entry version across disjoint fixed-width writes and
checked calls with concrete byte ranges in the same object. An effect with
an unknown byte footprint invalidates that byte-level entry information
for the affected object.
An integer read of a static block with a scalar C access class uses the
call's version when the whole block is the call's single checked write
range.

A declared little-endian `uint32` can be read as four complete indexed byte
reads. Each byte uses its own version. Click spells it with the bitwise OR
of four zero-extended and shifted unsigned bytes, using the same
expression as `integer::uint32_from_le_bytes`. Reading the representation
leaves access and definedness to the usual checks.

An indexed or exact read of a recorded view takes its identity from the
point. Rewritten and uncertified views keep their separate identity.

Preservation across a footprint reads both endpoint values from the goal
term. Each side of the goal is a read of the kept cell, and its version
must name that cell's value at one endpoint: the endpoint itself, a point
with the same memory, the version the endpoint retains for the cell, or the
term the endpoint's memory states the cell holds: a value the program stored
there, or the read a loop's `views` clause kept on entry.
Two goals that lower to the same term prove the same way however they were
written, so `old(g[0])` and `at(statement(1).region(1).entry, g[0])` agree
when nothing writes before statement 1.

Naming existing cells during a resource proof can change the view at a
point. The producer records which suffix only names cells and where it
started. A view with this evidence retains the point's indexed versions
when read directly and when execution next records a store. A replacement
without that evidence cannot use those versions.

A pending log of recorded transitions reaches a successor point even when
its final memory contents equal its predecessor's. Repeatedly requesting that
successor, or creating an evaluation frame there, retains its point ID. The
predecessor point and log identity select it; snapshot equality does not.

Use these terms in code, comments, diagnostics, and documentation. A model
field's version is its symbolic value; comparing it uses a borrowed
`StatePoint`, rather than inventing a memory version point for the field.

A typed `defined(*p)` fact retains the evaluation point along with the
address and type. Its memory view supplies the initialization and lifetime
information. The point lets raising name the original observation, including
when two recorded states have equal memory. A region footprint retains its
before and after points, so `close()` constructs the two definedness facts
at the recorded endpoints of the region.

## Memory history and resource context

A proof state keeps what memory did apart from who may use it
([state tactics and logical tactics](smart-and-simple-tactics.md#state-tactics-and-logical-tactics)).

The **memory history**, part of the program state, records what happened to
memory, independent of ownership: the program points a path reached and, for
each step between them, what it may have written, freed, allocated, or
initialized, and which block lifetimes ended. A step's write footprint is
given as address ranges, as a resource that bounds it, or both. The history
answers questions about memory between points: whether a cell can have
changed from `p` to `q`, what a step or a run of steps may have written, and
whether a block stays live from one point to another.

The **resource context** records who may do what at a point: the resources
the proof owns or views and their quantities, under the definitions of their
families. It answers whether a read or write is permitted here and what a
resource such as `list(child)` covers at this point.

A resource can name a set of addresses in the history. A call whose contract
says `consumes list(child)` may write anywhere in the list's nodes, which no
finite set of ranges lists, so its step records the consumed and borrowed
inputs as a bound: every write lies inside their footprint. That bound is a
fact about the step, so it belongs to the history, not to the resource
context, even though answering a question about it consults the resource
context for what `list(child)` covers. The kernel records it on the call's
`CallHavoc` step, and a region's footprint reads it from the steps between
the region's two points. This is how a later
`close()` carries a separate cell across such a
call (`mdtests/a_call_that_consumes_a_recursive_resource_bounds_its_footprint_by_it.md`).

A region's footprint, which `close()` checks a separation against, is what
the history records between the region's two points: each store, each call's
and bounded loop's write ranges, each seeded run, and each allocation the
region freed or retired. Some writes happen on no path to the point that
follows them. A loop's iterations that return to its head lie on no exit's
path, and a created thread writes on its own path, not its creator's. The
point after each records those writes in the creator's or the loop's terms,
so a footprint through it includes them. A region whose history does not say
what it wrote is incomplete, and nothing is separated from it.

Each structure changes only through its own tactics. Stepping extends the
memory history and may change the resource context through a callee's
contract; `fold`, `unfold`, `observe`, and `with` change only the resource
context. Logical tactics change neither: they ask both questions and record
the answers as facts.

## Blocks and pointers

Kernel memory is a map of named byte-sized blocks plus known cells. A
pointer is a semantic object:

```text
Address { base, offset }
```

These coordinates describe the raw address. A complete C pointer separately
carries its provenance and selected subobject bounds. Integer address equality
does not equate those bounds. C pointer arithmetic is scaled by the pointee
type: `int32*` adds four bytes per element, while `uint8*` adds one byte per
element.

Click's integer constant `0` converts to a single canonical null pointer in
pointer-valued return, initialization, assignment, argument, and comparison
contexts. Implicit integer-to-pointer conversions accept only zero.

Under the LP64 profile an object pointer has a 64-bit integer representation.
A pointer-to-integer cast retains the complete pointer, including its selected
subobject bounds, beside its numeric address. `address(p)` observes only that
address. Whole local, store/reload and aggregate copies retain a representation;
ordinary arithmetic, changes of integer format and partial overwrites discard
it. A lossless cast back preserves the selected bounds, including when the
target is `void*` or a character pointer. It does not apply the byte-view rule
for a direct pointer-to-pointer conversion. Converting a pointer from a
non-character type, including `void *`, to a character pointer, written or
implicit, forms the byte view of its allocation (C11 6.3.2.3p7, at TS 6010's
allocation granularity), so the result is not bounded by the member it was
formed from. GNU C arithmetic on `void *` is character arithmetic and forms the
same view; Linux's `container_of` steps back from a member that way. A
pointer to a struct's initial member, converted to a pointer to the struct,
points to the struct (C11 6.7.2.1p15): when the operand's bounds are a member
starting at its address and narrower than the struct, the result's bounds are
the struct's `sizeof` bytes there. Every other pointer conversion keeps the
value and its bounds, including an opaque pointer's: conversions between
character-pointer types, and conversions to `void *` or another object pointer
type.

C pointer comparisons state only integer address equality. Equal addresses do
not make equal pointer values or transfer bounds: one object's one-past address
can coincide with another object's first element. Nor do equal addresses give
equal contents: after `if (p == q)`, facts about `*p` say nothing about `*q`.
Where a proof needs that, and the two addresses are equal only when `p` and `q`
are one pointer, say so in the contract. The C comparison then gives `p == q`:

<!-- verified-example: mdtests/equal_pointers_give_equal_contents.md -->
```click
requires p == q or address(p) != address(q);
```

Comparison with null is exact;
null converts to integer zero, and a 64-bit word proven zero converts to the
canonical null pointer, including after clearing tag bits.

Incoming C words, opaque modular results and complete typed word reads have
independent opaque carrier identities. Numeric equality never identifies those
carriers or supplies pointer bounds. A complete word can name an opaque pointer
without granting allocation or access authority. An explicit contract can state
the full relationship using existing cast syntax:

<!-- verified-example: mdtests/a_cast_contract_preserves_an_incoming_packed_pointer.md -->
```click
requires ((word & ~1) as (struct node *)) == p;
```

This equality includes provenance and selected bounds. It lets a copied word
reconstruct `p` with those bounds. A modular callee must explicitly preserve
such a relationship when callers need it; `ensures result == word` preserves
only the number. Mathematical integers, integer model fields and pure numeric
function arguments carry no C representation.

Numeric tag arithmetic remains a separate theory. Low-bit additions, sets and
clears on retained pointer representations keep their source pointer whatever
the facts say: the evaluated word is the C expression, and facts never decide
whether the carrier survives. The conditions that make the carrier meaningful,
a bounded variable tag or a carry-free addition, are checked when the word is
cast back to a pointer: a fact or a cited tag bound discharges each, an
undecided one becomes an obligation, and a refuted one refuses the cast.
Mask identities require the corresponding alignment and tag bounds; casting
back requires the tag cleared. Incoming opaque words retain their identity
through low-bit masks; newly set tag bits must be cleared before a cast can use
the retained carrier. A logical read of a stored word names its version under
any spelling of the address; its stored value comes from the read-over-write
equation, not from the cell's carrier. An address equation such as `(word & ~3) == address(p)`
can recover numeric coordinates, but does not establish the full relationship
or authorize a dereference. Clearing a word known to contain only tag bits
recovers the unique null pointer.

See [integer representation policy](https://github.com/clicklang/click/blob/master/design/pointer-integer-representations.md)
for implementation details and remaining Phase B work.

Alignment is evidence, not a property of the pointee type. `aligned(p, n)`
holds when the address of `p` is a multiple of `n`; Click derives it from a
`malloc` or `new` block (16 bytes), from taking the address of a declared scalar
local (its type's alignment), or from an explicit contract or resource fact,
and it propagates through constant byte displacements. A block that a contract
`allocates` has only the alignment that contract states. See the language
reference for the proposition. An ordinary C load or store does not ask for
this evidence, so a misaligned one is not refused.

For `int32**` and `uint8**`, pointer arithmetic advances by the eight-byte
ABI width of each pointer-valued cell.

Memory diagnostics use these same source units. A refused scalar store names
the ownership for its actual width: a one-byte store to `uint8* s` at index
zero requires `owns s[0]`, not four bytes. See the
[byte-store refusal fixture](https://github.com/clicklang/click/blob/master/mdtests/viewed_byte_store_at_index_0.md).
A struct range covering whole
fields names them, for example `{p->left, p->right}`; an embedded field keeps
its dotted path. A range that cannot be expressed as whole source elements
uses an explicit byte cast, such as `((char *)p)[4..12]`. A coverage note that
compares byte offsets says so, and a load in its bounds names the field read,
such as `load(node->right)`.
Branch failures retain source layouts for current pointer locals, including
reassigned parameters and local aliases. A pointer whose source declaration
is unavailable uses explicitly identified byte units.

Pointer arithmetic stays inside the pointed-to object (C11 6.5.6p8): the
result must designate an element of the object or the position one past its
end. For a block whose size the kernel records, a local array or a heap
allocation, the displacement is checked against that size, also when the
pointer is known to be in that block only by an equality, as a call's result is
(`mdtests/a_pointer_a_call_returned_does_not_step_out_of_its_object.md`); a
`defined(p + k)` claim does not read that equality. For a block
whose size it does not record, which is every pointer parameter and every
symbolic or loaded pointer, the ranges the state holds in that block are the
only bounds it knows: forming `p + k` owes that the result lies within an `owns`
or `views` range of the object, one-past end included, or inside a `viewable`
span. A range the facts exclude the result from drops out; when they
exclude it from every held range the formation is refused as pointer
arithmetic that left the object, and when one range is left undecided its
bounds are owed as an obligation on the path where they fail; the normal path
does not assume them. Only a range based in the pointer's own object judges
it, so a range of `p` neither bounds nor refutes `q + i` under an alias
`p == q`. Displacing by zero owes nothing, and
a pointer whose object has no held range owes nothing at formation: the access
through it is what is refused then. Element coordinates are compared with
the range's own element width.

A byte pointer (a cast to a character type, or `void *` arithmetic) may move over
its whole object, so C code that forms one always owes its position. The
position is compared with the held range in exact bytes, whatever the range's
element width: `(unsigned char *)p + n * 4` reaches the end of `p[0..n]`, once
the facts show that the product does not wrap (`n <= 1000`, say; a bound
on `n * 4` alone does not show it). An empty range shows no position. With
no range held, the contract states the position, as in
`requires defined((p as (uint8*)) + n)`, and the caller proves it. A step
such as `container_of`'s, back from a member, needs the enclosing struct held or
its position stated; the member's own bytes do not show it.

A correct step in elements by an `unsigned long` `n` and then in bytes by `(long)n`
may not find its bound: add `have to_integer(n as int64) == to_integer(n);` and the
bound over Integers, as in `have to_integer(n) * 3 <= to_integer(k) * 2;`, or step by
`n` without the cast. A pointer a call returned is judged at the one pointer the
facts equate it with, in the range at that pointer or at its object's start
(`mdtests/a_byte_step_back_from_a_returned_end_pointer_stays_in_the_range.md`).

An index between 0 and `n` keeps a byte pointer in `p[0..n]` without the product
(`mdtests/a_byte_offset_below_an_element_count_stays_in_the_range.md`). For a step
from a stated position, compare the two offsets over Integers when the bound is
written another way: with `defined((p as (uint8*)) + (n + 1))` and `i <= n * 1`,
add `have to_integer(i) <= to_integer(n + 1);`
(`mdtests/a_step_from_a_stated_position_takes_its_bound_over_integers.md`).

A step between two stated positions tries only a few of the positions stated
from one pointer. When a contract states more than eight, name the right one:
prove a theorem that takes both positions, and `apply` it before the step
(`mdtests/a_step_below_one_of_many_stated_positions_names_it.md`).

Pointers into distinct live objects compare unequal under `==` and `!=`, with one
exception. C11 6.5.9p6 lets a pointer one past the end of an object equal
the start of a different object when the implementation happens to place
the second directly after the first, and the kernel does not model object
placement. A comparison in which one operand may be one past the end of its
object and the other may be the start of a different object is therefore
refused, naming the one-past-the-end operand, rather than decided; when the
facts leave the configuration open, the path in which it holds is owed as a
refused path beside the comparison. Two objects' starts, two pointers into one
object, and comparisons with null are decided as before. The kernel's
objects are nonempty, so a pointer at its object's start is never taken for
its end.

Distinct objects have distinct addresses only while both are live. An address
outlives its object, whose storage a later object may reuse. So `==` between
pointers into distinct objects is decided unequal when each object is shown to
be live at the comparison: a global, a local or allocation that has not ended,
or memory the function holds through `owns` or `views`. Otherwise both branches
are checked. A comparison in the program also has to show that it does not depend on
a reused address, so a parameter that is compared needs `views p[0..1]` or
ownership in the contract
([Comparing two pointers](undefined-behavior.md#comparing-two-pointers)).
Integer addresses (`uintptr_t`) follow the same rule, and each must also be known to lie inside its object: one
past the end of an object may be the start of another. Saved words with tag bits
are never decided from the objects.

A stated `separate(memory(a), memory(b))` says that no byte of one has the
address of a byte of the other, and it stays known after either object ends. So
two different objects prove it only where both ranges are shown to lie in living
objects: storage the function's own state records, a parameter, or memory it
owns or views there. A `viewable(...)` fact is not enough: it stays known after
a call that took the bytes and may have freed them
(`mdtests/a_block_a_call_may_have_freed_is_not_separate_from_a_new_one.md`). Also
refused are the separation of a live object from a freed block or an ended local
(`mdtests/a_separation_from_a_freed_block_is_refused.md`), that of bytes outside
a view that may be empty
(`mdtests/a_possibly_empty_view_does_not_make_its_pointer_live.md`), and that of
a range that may leave its object, whose end can be where the next one starts
(`mdtests/a_range_past_its_object_is_not_separate.md`): for `int a[1]`, state
`n <= 1` before separating `a[0..n]`, and for `a[i..i + n]` state the sum as a
C value, `to_integer(i + n) <= 4` and `to_integer(i) <= to_integer(i + n)`
(`mdtests/a_range_given_by_its_length_is_separate_from_another_object.md`).
State it while both are alive
(`mdtests/a_separation_of_living_objects_outlives_them.md`), and for an element
of a viewed range at a symbolic index, state the whole range first
(`mdtests/an_indexed_element_is_separated_through_the_whole_range.md`). A local
whose address the function never takes is separate from every other object at
any point; a range at a 64-bit index needs its `viewable(...)` for that, since
such an index passes over every address.

A block a call returns under `allocates(result, n)` may be empty when the
contract allows `n == 0`, and an empty block may share another's address. Such a
block needs a byte shown at the comparison too: a readable first cell, or a size
the facts there show positive, such as `requires n >= 1`
(`mdtests/live_blocks_the_caller_knows_are_nonempty_differ.md`).

Three true claims about integer addresses of different objects have no known
proof:

- Two saved addresses differ, when they are compared after both blocks were
  freed. A comparison made while both are live is decided.
- `(uintptr_t)a + k != (uintptr_t)b + k`, the same offset added to both.
- Tagged addresses differ, such as `((uintptr_t)&x | 1) != ((uintptr_t)&y | 1)`.

## Byte view of integer cells

Known cells are typed: a store of an `unsigned int` records one four-byte
integer cell, not four bytes. A one-byte C access (`unsigned char` or
`signed char`) at a constant offset that lands inside a wider integer cell at
a constant offset of the same block, including at the cell's own address,
uses the cell's byte representation. That representation depends on the
target's byte order, so the view exists only for a little-endian target;
both selectable targets are. Under little-endian order byte `k` of an integer
value `v` is `(v >> 8k) & 0xFF`:

- A one-byte load reads that byte. An `unsigned char` load reads it as is;
  a `signed char` load reads its sign extension when the byte is a constant
  and is refused when it is symbolic.
- A one-byte cell of one character type reads through the other as the same
  eight bits: a byte has one name, its unsigned value, and a `signed char`
  read is its two's-complement reinterpretation. Plain `char` is one of the
  two, unsigned on the kernel target and signed on the user-space target.
  A constant fact about either read decides the other: `u[0] == 200` gives
  `s[0] == -56`, and `s[0] == 7` gives `u[0] == 7`.
- A one-byte store updates the wider cell in place,
  `(v & ~(0xFF << 8k)) | (b << 8k)`, keeping its type and address. No
  separate one-byte cell is added, so the storage keeps a single description.
  A signed 16- or 64-bit cell is updated only when both its value and the
  byte are constants; otherwise the store forgets the wider cell, as any
  partial overwrite does.

The containing cell is found by a bounded lookup of the at most seven
preceding constant offsets in the accessed block; it does no work for cells
elsewhere in memory. Byte view reads apply to C execution only: a
specification load reads the cells at its version point without it.

The following stay refused. A byte of a pointer cell has no view: its
representation is opaque, so a one-byte read of a copied pointer fails as a
load that does not fit the cell, and a one-byte write forgets the pointer
rather than editing it. Several one-byte cells are never assembled into a
wider integer load. A float or `_Bool` cell, a symbolic offset, and any byte
order other than little-endian have no view either.
`mdtests/byte_representation_buffer_byte_read.md` and
`mdtests/byte_representation_byte_mutation.md` verify reads and a defined
mutation through a `memcpy` buffer;
`mdtests/byte_representation_pointer_bytes_refused.md` and
`mdtests/byte_representation_pointer_byte_write_refused.md` pin the pointer
refusals. The design record for representation copies, the byte view, and the
reinterpretations that stay refused is
[Byte representation](../internals/byte-representation.md).

## Heap blocks and lifetimes

The supported `malloc`, `calloc`, and `realloc` forms have a null outcome and a
successful outcome. Success creates a fresh block identity at offset zero, with either
the exact LP64 size of `struct T`, a verified typed size such as
`count * 4`, `count * sizeof(uint8)`, or `count * sizeof(struct T)`, or an
arbitrary positive byte size. Heap identities are not reused within a proof.
Fresh `malloc` bytes are
uninitialized, so ownership permits stores but does not make an unstored cell
readable; successful `calloc` cells read as zero or null until overwritten.
A store over any byte of a cell ends that cell's zero reading, whether the
store is narrower than the load and lies inside it or wider and contains it.
Pointer-array `malloc` uses `count * sizeof(int32*)` or
`count * sizeof(uint8*)` with the eight-byte LP64 pointer stride; pointer cells
are uninitialized until stored, and the complete pointer-array range is
reclaimed by `free`. Matching pointer-array `calloc` uses the same range and
initializes each cell to the canonical null pointer until a store overwrites it.

Initialization is recorded apart from values. Fresh heap bytes, automatic
storage, and memory a contract holds as `uninitialized(p[a..b])` start
uninitialized
([uninitialized memory](../reference/language/index.md#uninitialized-memory)),
and a plain `owns`, `views`, or `consumes` clause requires the caller to have
initialized the bytes it lends. A store initializes its bytes.
Such a clause over a struct promises its fields only, so its padding starts
unwritten too. That is recorded per clause, as the objects' start, stride and
gaps: an access is placed by its offset modulo the stride, and one that keeps
to the fields owes nothing, whatever its index.

The same record holds the spans of values whose bytes Click does not know: a
Rust enum wider than one byte, whose variants may leave bytes unwritten, and a
value of a type parameter, which may be a padded struct. A store of such a
value, and a local or by-value input that holds one, records its span too. The
value is initialized, and a clause at its own type promises only that. A clause
over its bytes needs `defined` evidence for each of them. This is so for every
variant: `Some(7)` in an `Option<u32>` writes all eight bytes, and Click does
not say so.

A loop head stands for every pass. Where a pass may store such a value and a
clause of the loop names one there, its bytes are unknown at the head. A pass
that puts one over bytes the head holds as written is refused; declare the
memory at the value's type in the loop, as `owns *p`.

A call that produces such bytes as written, as `memset` and `memcpy` do, makes
them known when their offset and length are constants. A clause over them then
needs no `defined` evidence. They stay known until such a value may be stored
over them: a store, a clause at the value's own type or a copy. One in any other
object ends it too, since the two may be the same storage by another name. A
loop starts with none known, and a join keeps those every path knows.

A contract with a raw view and a raw writable range can move unwritten
bytes over initialized ones. With a [representation equality](../internals/byte-representation.md#snapshots-and-copies)
such as the one in `memcpy`, each destination byte is written where its source byte
was. The equality is a fact: the proof applies
[`bytes::copied_bytes`](../reference/library/index.md#bytescopied_bytes) or a law for
the copied type to read it, at any offset and size and for any function whose
contract states it. A weaker summary can leave the caller unable to prove
initialization of any byte in the affected output.

A struct assignment leaves the padding of its destination unwritten, whatever
was written there before. At a loop head this holds for every struct whose padding a pass
may leave so, and the padding is unwritten after the loop too. A pass that
writes the same bytes again on every path back to the head keeps them written.
Some correct loops are refused:

- A pass that calls a function owning one struct with padding makes the padding
  of every such struct the loop owns unwritten. Leave a struct the loop does not
  change out of its `owns` clauses
  ([example](https://github.com/clicklang/click/blob/master/mdtests/a_struct_left_out_of_a_loops_owns_clauses_keeps_its_padding_written.md)).
  A function that only `views` the struct leaves its padding as it was
  ([example](https://github.com/clicklang/click/blob/master/mdtests/a_loop_that_lends_a_struct_to_be_viewed_keeps_its_padding_written.md)).
- A struct held in a folded resource has unwritten padding at the head. Keep the
  resource unfolded across the loop
  ([example](https://github.com/clicklang/click/blob/master/mdtests/a_struct_held_unfolded_across_a_loop_keeps_the_padding_a_field_copy_leaves.md)).
- A pass that leaves padding unwritten by `memcpy` over a struct that was
  written before the loop. Assign the struct instead.
- Bytes written again inside a C++ `try` do not count as written on every path.

A store the facts cannot place (`a[u] = 7` where `u` may name several
elements), ordinary call or loop havoc, or a join can forget cached values
while keeping the bytes initialized. A later read can have an unknown value.
A join,
of a C `if` or of a proof `if` or `match`, keeps a value every incoming path
holds for the same cell, since that is the cell's value whichever path was
taken. It also preserves an uncached read when the recorded paths from every
incoming memory show that its complete byte range is unchanged. This uses the
same checked read-preservation rule as other memory transitions, and does not
require restating the fact in the branch interface. It forgets the rest
(`mdtests/a_join_keeps_a_cell_both_arms_agree_on.md`,
`mdtests/a_join_forgets_a_cell_the_arms_disagree_on.md`). It
keeps a byte initialized only when every incoming path initialized it, and a
read at an element index the facts bound (`0 <= i < n`) is initialized when
every element the index may name is. A declaration with an initializer
(`int32 a[4] = {1};`) initializes every byte of its object. Whole-struct
assignment copies a member whose value was forgotten but whose bytes are
initialized as an unknown value, so the destination member is initialized
too; a member nothing wrote is still a read of uninitialized storage. A
successful `realloc` keeps the old block's initialized bytes initialized up
to the new size, and the bytes it grows by start uninitialized.

For a directly admitted initialized input range of complete scalar or pointer
cells, the entry also publishes a pure fact of the form
`forall (k: int32) { lo <= k and k < hi implies defined(p[k]) }`
(or `uint64` for a wide range). The binder ranges over the clause's element
coordinates. Use ordinary `instantiate` with the two bounds to select a read.
Publication constructs one quantified fact per admitted clause; it does not
visit the cells or inspect memory history. The fact describes the entry
state, not every later state. Inactive guarded clauses, `uninitialized(...)`
inputs, and constructor destination storage do not supply it. Aggregate ranges
with padding or multiple cell types do not supply a scalar-array fact.
See [`initialized_input_ranges_publish_definedness.md`](https://github.com/clicklang/click/blob/master/mdtests/initialized_input_ranges_publish_definedness.md),
[`uninitialized_input_does_not_publish_definedness.md`](https://github.com/clicklang/click/blob/master/mdtests/uninitialized_input_does_not_publish_definedness.md),
and [`initialized_input_fact_does_not_survive_free.md`](https://github.com/clicklang/click/blob/master/mdtests/initialized_input_fact_does_not_survive_free.md).

A checked call retains input propositions independently established by the
incoming context's indexed facts and scalar condition checker. Retention does
not repeat memory or ownership derivations, and a pending call obligation
cannot establish its own premise. Retained read terms keep their pre-call
version point; they describe the post-call value only when checked read preservation
connects the two points. See `mdtests/call_checked_input_facts_keep_prestate.md`.

Heap arrays of structs are byte-backed allocations whose indexed member
addresses add `i * sizeof(struct T)` before applying the field offset. This
keeps the allocation size and field access aligned with the declared ABI,
including structs whose size is not a multiple of four.

A pending `realloc` keeps its old block live until the result is refined, but
the call takes that block's allocation and memory resources, so nothing can use
the block in between, and its pointers cannot be compared either (see
[Undefined behavior](undefined-behavior.md#freed-pointers-are-indeterminate)).
Failure removes the pending result and gives the old resources back. Success records a
free edge for the old block, allocates a fresh block, copies the initialized
cells whose complete byte ranges fit in the new size, and transfers the
complete allocation and memory resources to the fresh block. The old and new
resources use typed logical units when the sizes are exactly divisible by
the pointer's element width and byte units otherwise. This applies to every
pointer type `realloc` accepts, listed in
[Heap allocation](../reference/language/c.md#heap-allocation), including raw
byte sizes. A partial cell is conservatively not
reintroduced as initialized. For a bounded zeroed `calloc`
source, the successful result also records the preserved zeroed prefix; any
grown tail is uninitialized and is not treated as zero.

Click tracks two different facts on the successful branch:

- owned memory for the complete object permits reads and writes;
- `allocation(p, bytes)` is the exclusive authority and obligation to end that
  allocation's lifetime; `bytes` may be a supported symbolic runtime size.

`free(p)` requires both facts for the complete allocation and consumes them.
`free(NULL)` changes nothing. An interior, stack, opaque, or already-freed
pointer is not a valid free target. A successful free ends the whole block's
lifetime; all aliases and derived addresses then reject loads and stores, and
a second free is diagnosed separately. Their values are also indeterminate,
so comparing, subtracting, offsetting, truth-testing, or converting such a
pointer to an integer is refused as undefined behavior, while copying,
storing, or overwriting it is not (see
[Undefined behavior](undefined-behavior.md#freed-pointers-are-indeterminate)). Verified function exits also check
that live allocation authority was returned through the contract or freed.

The allocation/null refinement and allocation/free transitions are recorded
as memory-derivation edges. Registering the pending result has an explicit
memory-preserving edge, allowing existing loads and memory resource facts to cross the
unresolved state. Failed allocation removes that metadata and returns to the
pre-allocation memory identity without producing allocation authority.
Successful allocation starts from the pending memory but introduces only
its fresh, uninitialized block. A successful `free` records a `HeapFreed`
step in the memory history, with the block's exact base and possibly
symbolic byte size. This is deliberately distinct
from an owned byte range: deallocation changes which allocation identities
are live, while an owned range bounds ordinary stores. Exact contract
checking and modular call verification therefore use the same allocation
model as direct execution without pretending deallocation is a byte write.

Writes to a block freshly allocated by the current function are internal while
that block is being initialized: they do not mutate memory that was externally
visible at function entry. The function must still return the new access and
lifetime authority in its contract or free it. Registering allocation authority
for already-owned storage immediately before a direct `free` is likewise
bookkeeping, while the actual free remains an explicit allocation effect.

## Argument memory and aliasing

Function pointer parameters are modeled as symbolic offsets into one shared
external argument-memory block. The identity of that external block is not
assumed distinct from null, so an unconstrained pointer parameter retains both
its null and non-null executions. Distinct pointer parameter names do not imply
non-aliasing.

If a proof relies on non-overlap, state it:

<!-- verified-example: mdtests/copy_n_segment_invariant.md -->
```click
requires separate(memory(dst[0..n]), memory(src[0..n]));
```

This is intentionally C-like. C functions can be called with aliased pointers
unless their contract rules that out.

Ownership is located by the address it names, not by the written form
that introduced it. A memory resource is held at a pointer, and two pointers an
*exact* equality proves equal are one address, so where a proof has introduced
ownership through a name the C program does not use — the pointer payload of a
matched resource arm is the case that matters, since it is a fresh symbolic
pointer at any frontier — the arm's clauses are instantiated at the equal
pointer instead. The read, the write, the cell's load identity, the child
resources' arguments, and the body a later `fold` requires then all name the
one address as the program writes it. Only an assumed pointer equality
between two blocks does this, read from the index those facts are filed in: a
disequality or a disjunction is not an alias, an equality inside one block is a
`AddressOffsetEqual` that cannot exchange a block at all, and the exchange
never moves an offset. See
[resources](resources.md) for the rule as it appears at `unfold` and `fold`,
`mdtests/binding_cell_read_through_equal_local.md` for the reduction with its
two negatives, and `mdtests/rb_ascending_walk_to_root.md` for the ascending
walk that needs it once per iteration.

## Viewable ranges

Use `viewable` to prove memory safety:

<!-- verified-example: mdtests/viewable_segment_forms.md -->
```click
requires viewable(p[0..3]);
requires viewable(p[0..n]);
requires viewable((p + 1)[0..n - 1]);
```

Segment forms are half-open element ranges whose cells have the type the
range's base points to. For `int32 p[]`, `viewable(p[0..n])` means cells
`p[0]` through `p[n - 1]` are available for four-byte `int32` access. For
`uint8 p[]`, the same form covers `n` one-byte elements. The element is the
pointee of the base's type as the elaborator types the base where the range
is written, whatever form the base takes, and lowering reads only that
stored type: there is no shape-based or `int32` fallback. A range whose base
points to no integer, float or pointer is refused. `owns o[0][0..3]` for
`uint8 **o` covers three bytes of `*o`
(see
[`a_byte_range_through_a_pointer_to_pointer_ends_at_its_last_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/a_byte_range_through_a_pointer_to_pointer_ends_at_its_last_byte.md)).
A loop clause's range, written in the contract or in a proof's `loop { ... }`,
elaborates in the scope of that loop's head (see
[`a_proof_loop_byte_range_through_a_pointer_to_pointer_matches_the_held_bytes.md`](https://github.com/clicklang/click/blob/master/mdtests/a_proof_loop_byte_range_through_a_pointer_to_pointer_matches_the_held_bytes.md)).
A range in a proof script (`observe`, `release_view`, `unfold`, a branch's
`ensuring` interface) elaborates where the proof states it, as a `have` goal
there does (see
[`a_byte_range_observed_through_a_pointer_to_pointer_is_its_held_bytes.md`](https://github.com/clicklang/click/blob/master/mdtests/a_byte_range_observed_through_a_pointer_to_pointer_is_its_held_bytes.md)).
Function contracts, extern and library contracts, theorems and resource
bodies elaborate their ranges from their declarations: a qualified static
(`owns data::bytes[0..3]` for `static unsigned char bytes[3]` steps by one
byte, see
[`a_byte_range_over_a_qualified_static_array_steps_by_one_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/a_byte_range_over_a_qualified_static_array_steps_by_one_byte.md)),
a row of a multidimensional array, a global an extern contract names, and a
resource body's fields and witnesses. A field segment takes its field's
declared type. A whole object (`owns *obj`) and a struct range are carried
as `int32` words that the record layout splits into fields, and a whole
object of a symbolic layout (`p[0..sizeof<T>]`) is its bytes.

Native `uint64` element ranges preserve their full counts.
A prefix of the suffix at `p + (whole - remaining)` retains read authority
when `remaining <= whole` and the requested span is at most `remaining`.
The first-byte read additionally requires a positive remaining count; the
native bounds are not replaced by their low words. See
[`native_nonempty_suffix_first_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/native_nonempty_suffix_first_byte.md).

A same-base prefix
can be proved from a held view and an explicitly selected unsigned coverage
bound. For byte elements, `requested <= held` covers the prefix; for wider
elements, compare the complete nonwrapping byte spans as well. The source
view must remain live at the destination point. A low-word bound
supplies no full-width coverage.
A shifted byte subrange additionally needs its exact nonnegative offset to
fit the source span, and the requested count to fit the source span
minus that offset. This subtraction guard prevents unsigned wrap from
creating coverage. The query uses structural parent addresses or an explicitly
selected source; it does not scan other ranges in the block.

See [the native prefix fixtures](https://github.com/clicklang/click/blob/master/mdtests/native_view_prefix_narrowing.md)
and [native byte-window fixtures](https://github.com/clicklang/click/blob/master/mdtests/native_view_window.md)
for explicit proofs with `deduce(...)`.

Symbolic memory access usually needs:

- a covering viewed or owned memory resource, or a separate viewable range
- lower and upper index bounds
- loop invariants if the bounds are established by a loop

Viewed and owned memory resources imply viewability for the covered range. A separate
`viewable(...)` clause is useful when a proof needs viewability without access
permission, or when it needs a larger structural range than the immediate
permission covers.

A checked universal fact that reads every `int32` cell under the exact guard
`0 <= k and k < n` also certifies `viewable(p[0..n])` for that same memory and
base. This lets a modular copy or initialization postcondition re-establish the
initialized prefix without an extra ad-hoc viewability proposition. A narrower
guard, another base, or a read at another version point does not establish the range.

Use `viewable(p[lo..hi])` for the same kind of viewability fact when Click
expects a proposition, for example in a composite resource `fact`. `viewable`
does not grant read or write authority; it only supplies the pure fact needed
to justify loads from that range when the index bounds are known.

In an explicit proof, use proposition-level `at(...)` to refer to viewability
at a recorded point:

<!-- verified-example: mdtests/viewable_segment_forms.md -->
```click
have at(region(0).entry, viewable(p[0..n])) by {
    close();
}
```

This reads the whole viewability proposition at that point. In particular, its pointer,
range bounds, and memory state are all interpreted at `region(0).entry`.
Writing `viewable(at(region(0).entry, p)[0..n])` is not equivalent: that
would read only the pointer expression there but still ask whether it is viewable in
the current memory.

## Old memory

`old(expression)` evaluates in the function-entry state:

<!-- verified-example: mdtests/c_fragments_in_contracts.md -->
```click
ensures p[0] == old(p[0]);
```

For quantified old-memory postconditions:

<!-- verified-example: mdtests/forall_array_segment.md -->
```click
ensures segment_unchanged: forall (k: int32) {
    0 <= k and k < n implies p[k] == old(p[k])
};
```

Pointer-writing loops do not implicitly preserve old memory. Use explicit loop
invariants, loop effect summaries, or separation facts.

When an array parameter is passed to a pure Click function or predicate,
`old(p)` means the entry-state array ref, not just the old pointer value:

<!-- verified-example: mdtests/compare_swap2_permutation.md -->
```click
ensures pair_permutation: permutation::permutation(p, old(p), 0, 2) by {
    reveal(permutation::permutation(p, old(p), 0, 2));
}
```

The current `p` argument carries post-state memory. The `old(p)` argument
carries function-entry memory. Both carry the same C pointer value unless the
pointer variable itself changed.

Every read in a predicate body uses the state of the pointer it starts from.
In `kept(old(p), p)` with the body `a->x == b->x`, `a->x` reads entry memory
and `b->x` reads post-state memory
(`mdtests/a_two_pointer_predicate_reads_each_field_in_its_own_state.md`).

In such a predicate a `let` name for a pointer reads in that pointer's state:
after `let c = b`, `c[0]` reads where `b[0]` does. A pointer of no known
state, such as a match binding, a quantified pointer or a conditional whose
branches are at different states, is refused there. Read through a parameter
instead, or give every array at one state.

A fact about a predicate that reads only its parameters' own blocks holds
until one of those blocks is written. A body can also read other memory,
through a loaded pointer such as `p[0][0]` or a cast of a `void*` parameter.
A fact about such a predicate names the whole state, so any later write ends
it at the current state; `P(at(point, p))` still names the earlier one
(`mdtests/a_predicate_through_a_loaded_pointer_holds_where_it_was_proved.md`).
When no parameter can carry a state, as when the only one is a `void*`, the
predicate reads the state it is written in
(`mdtests/a_predicate_over_a_void_pointer_alone_reads_the_current_state.md`).

Freeing an allocation ends its lifetime only in the current and later states. A load
inside `old(...)` remains a historical entry-state value. A proof term's load is
a logical read, which needs no permission in its state; only a load the state
shows freed or ended is refused, so the corresponding current-state load is
rejected as use-after-free.

## Write footprints and frames

Caller-owned ranges retained across a checked call use the shared address-class
owner selector. A transitive equality between native model pointers can select
a retained field even when the pointer representations have different symbolic
blocks. Coverage still checks the complete byte span; borrowed views do not
become owned frames, and a context without the alias has no lookup support.
Recorded call states can outlive the equality-input lineage that first
prepared their frame index. During recheck that index may identify a candidate
owner, but the current equality graph must establish the candidate's address;
the earlier graph supplies no equality evidence. This uses only the selected
owner, without republishing the frame or rechecking unrelated equality inputs.

A function's write footprint is the memory its contract owns:

<!-- verified-example: mdtests/contract_owns_write_footprint.md -->
```click
owns p[0..n];
owns dst[0..n];
owns counter[0..1];
```

A contract that owns nothing changes no memory visible at function entry.
Stack-local writes and initialization of a function-fresh allocation are always
allowed. The owned memory is an upper bound on externally visible writes, not a
promise that each cell changed. Allocation and deallocation must still satisfy
their separate allocation/resource obligations.

Static-storage objects are initialized once before program startup. The
designated program-entry state owns those initialized values; certifying an
ordinary function starts with the same storage objects but does not restore
initializers for mutable objects. A function may therefore rely on a mutable
initializer only through its precondition (for example, `requires counter ==
3`) or through the program-entry proof. Const-qualified objects are the
exception: because a valid C program cannot modify them, their initializers
remain stable facts. Calls preserve the caller's current static-storage
values.

Loop-level effects describe dynamic writes inside a loop. Step effects describe
one loop body iteration and may use iteration locals.

## Local stack memory

Local scalar address-of and local arrays allocate stack memory blocks named like
`local:x`. Local stack bookkeeping is not externally visible for function-level
effect checks.

Automatic storage is not initialized by declaration. A scalar declaration such
as `int32 x;`, a pointer declaration such as `int32* p;`, and the cells of a
local array have no readable value until the program writes them. Reading one
first is modeled as undefined behavior; taking its address or assigning to it
is allowed.

Example:

<!-- verified-example: mdtests/local_array.md -->
```c
int32 local_array_roundtrip() {
    int32 a[3];
    a[0] = 5;
    a[1] = 7;
    return a[1];
}
```

The local array block is ordinary memory for load/store semantics, but it does
not count as an external mutation.

A local's frame owns its bytes, so a function can lend a local array, or a
scalar's address, to a callee that owns its buffer, such as
`snprintf(tmp, sizeof(tmp), ...)`. Owning memory lets a callee write it but
does not say it did: a callee states the bytes it initialized with `ensures
defined(...)`, which its own proof checks, and after the call the caller may
read exactly those. The Click `snprintf` contract states `defined` for
each character it writes. Without such a postcondition a never-written cell
stays unreadable, even after a callee that owned it
(`mdtests/a_local_lent_to_an_owning_callee_is_initialized_after_the_call.md`,
`mdtests/a_local_no_callee_owned_is_still_uninitialized.md`).

## Click array refs

A pure Click function or predicate parameter written as an array or pointer:

<!-- verified-example: mdtests/click_array_refs.md -->
```click
predicate same_first(a: int32[], b: int32[]) {
    a[0] == b[0]
}
```

receives pure array refs for `a` and `b`. Each ref carries:

- the source program point and its memory view, or a bare memory view for a producer without a recorded point
- a C pointer
- an element type, currently `int32` or `uint8`

Indexing `a[k]` inside the predicate loads from `a`'s carried memory, not from
some global ambient predicate memory. The element type decides pointer scaling
and whether the load yields an `int32` or `uint8` value. This lets
`same_first(p, old(p))`, or the standard `permutation::permutation(p, old(p), lo, hi)`,
compare post-state `p` to entry-state `p` without copying an array.

A recorded heap array can use its allocation point or a later write as its
version. Effects on other known objects preserve that version. Releasing the
allocation retires its indexed version.

See [Surface Click and Kernel Click](surface-and-kernel.md) for the full C-pointer versus Click-array-ref
model.
