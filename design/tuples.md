# Tuples

Status: T1 implemented (specification and contract tuples). T2's first
two increments implemented (tuple program values, `split_at`, `fn`
signatures; shared-reference components and the `enumerate` pair). T3
implemented for `split_at` and `split_at_mut`, library contracts. The
`assert_eq!` pair and the rest of T2 are planned below.

Click had no tuple type. A Rust program's tuples were read as special cases
in the importer (`split_at` destructuring through `MirLocalId::SliceComponent`,
`enumerate` pairs, `assert_eq!` borrow pairs), and a contract could not name a
pair at all. This record adds tuples to Click with Rust's syntax and meaning,
in three steps.

## Design check

```text
Design check
- Part: frontends (fast): Surface parsing, declaration expansion, printing.
  No kernel, fact-store, decision or search change.
- Why this part: a tuple is a datatype of one constructor, which the kernel
  already represents, checks and eliminates; only its spelling is new.
- Fast: no new read of any index. Parsing `(a, b)` and `t.0` is linear in the
  text; resolving `t.0` reads the receiver's already-inferred type (the
  existing typed method resolution, one lookup by the receiver); the library
  carries 13 fixed definitions (arities 0..=12), the same per-selection cost
  as any library datatype. Printing a match checks its one arm. No new scaling
  test: no operation's work grows with anything but the written tuple.
- Slow: none. `(a, b).0 == a` needs no search: lowering a match on a
  constructed value selects the arm by construction, as for every spec enum.
- Fact-stable: lowering reads no facts for tuples. A projection lowers to
  the same match term whatever the facts; a known constructor scrutinee is
  selected structurally, as before.
- Failure: a projection on a non-tuple, an out-of-range component, a
  projection whose receiver's type is not known, and a one-component tuple
  without its trailing comma are refused with the written form named. (T1
  also refused a tuple in a `fn` signature; T2 accepts one.)
```

## Syntax and meaning (T1)

| Form | Example | Meaning |
|---|---|---|
| Type | `(int32, uint8)`, `(Integer,)`, `()` | the tuple type of those components |
| Value | `(x, y)`, `(x,)`, `()` | the tuple of those components |
| Projection | `t.0`, `t.1`, `((x, y), z).0.1` | the component at that index |
| Destructuring | `let (a, b) = t; a + b` | binds each component in the body |
| Pattern | `match t { (a, b) => a }` | the same, as a match arm |
| Equality | `(x, y) == (u, v)` | componentwise |

As in Rust, `(a)` is `a` parenthesized and the one-component tuple needs
its trailing comma, `(a,)`. `()` is the unit tuple in specification types
and values. Components may be any Click value type: C scalars and pointers,
`Integer`, spec enums, slices, and tuples. A tuple has at most 12
components, the arity Rust's standard library implements its traits for.

```click
function swap(p: (int32, int32)) -> (int32, int32) {
    (p.1, p.0)
}

theorem construction_and_projection(x: int32, y: int32) {
    ensures (x, y).0 == x by close();
}

theorem equality_is_componentwise(x: int32, y: int32, u: int32, v: int32) {
    requires (x, y) == (u, v);
    ensures x == u by close();
}
```

## Representation

A tuple type of arity `n` is a built-in datatype of one constructor whose
fields are its `n` type parameters. The Click library carries the
definitions of arities 0 to 12 (`src/surface/tuples.rs`), named `(tuple)n`, a
name no declaration can spell, so a program's own `spec enum` cannot collide
with one. The constructor has the same name. So:

- `(a, b)` is the constructor application, its type arguments inferred
  from its components or from the position's expected type, as for
  `List::Cons(x, xs)`.
- `t.i` is the single-arm match `match t { (_0, ..., _n-1) => _i }`. The
  parser reads `t.0` as a method `.0` on `t` (no C field starts with a
  digit), and typed method resolution, which knows the receiver's type,
  rewrites it once the arity is known. A projection of a projection,
  `t.0.1`, reads the inner projection's component type.
- `let (a, b) = t; body` and the arm `(a, b) => body` are the match with
  that arm.

Nothing is new in the kernel. Constructor formation, constructor equality
(congruence and injectivity), match lowering, symbolic case splitting
(`match t { (a, b) => { ... } }` in a proof) and raising all apply to tuples
as to any `spec enum` of one variant.

Projection of a constructed tuple simplifies by construction: lowering a
match whose scrutinee is a constructor selects that arm and binds the
fields, so `(a, b).0` lowers to `a`. A projection of a symbolic tuple `t`
stays the retained match term, which the existing retained-match rewriting
reduces once `t` is known to equal a constructor; a proof `match t` gives
that equality.

In an equality the kernel retains a known-constructor match, as for every
spec enum, and `close()` reduces a retained match whose scrutinee is a
constructor: `(x, y).0 == x` closes. A projection of a projection,
`((x, y), z).0.1`, needs the inner step written,
`have ((x, y), z).0 == (x, y) by close();` and a `rewrite`, because the
retained outer match's scrutinee is a match, not a constructor.

Equality is the datatype's: two constructions are equal exactly when their
components are (injectivity and congruence). Surjective pairing, `t ==
(t.0, t.1)` for a symbolic `t`, holds and is proved by a proof `match t`,
which introduces `t == (a, b)`. `close()` does not yet derive `p == q` from
`p.0 == q.0` and `p.1 == q.1` for two symbolic tuples, even after matching
both; that needs the projection of a matched symbolic tuple to rewrite to
its binding, which is the same gap a one-variant `spec enum` has today.

Known raise-lower audit findings (`click audit raise-lower` on
`mdtests/tuples_construct_project_and_compare.md`): facts that an `unfold`
substitutes a constructed tuple into, and facts a `rewrite` or a smart
rewrite produces over matches, report `differs`, `unraised` or `polarity`.
The same fixture written with a user `spec enum Pair<A, B> { Pair(A, B) }`
on the unchanged verifier reports the same `differs` and `unraised`
findings, so they are pre-existing retained-match defects, not tuple
spellings; they are not fixed here.

## Raising and printing

Every printer spells the tuple datatype `(A, B)`, the constructor `(a, b)`,
a match pattern `(a, b)`, and a single-arm tuple match whose body is one of
its bindings as the projection `t.i` (parenthesizing a compound `t`). Each
spelling parses and lowers to the term it was printed from: binding names
are not part of a kernel term's identity (`BindingNames` compares equal),
so `t.1` and `match t { (a, b) => b }` are the same term. The spelling is
chosen from the term's own structure; no candidate form is tried.

## Departures from Rust

- A Click `match` arm binds names only: tuple patterns do not nest, and
  `(a, b)` in a pattern binds each component to a name. Rust's nested and
  literal patterns are later work.
- A destructuring `let` takes no type annotation; write it on the value,
  `let t: (A, B) = v;`.
- A parenthesized type `(A)` is refused rather than read as `A`.
- Integer literal components take their type from context like every Click
  literal; Rust would default an unconstrained `(1, 2)` to `(i32, i32)`.

## Plan

### T1: specification tuples (this change)

Tuple types in pure function, predicate and theorem signatures and in
Rust interface contract types; construction, projection, destructuring and
tuple match patterns in spec expressions and contracts; type checking
through the existing datatype checks; lowering through the existing
constructor and match lowering; printing and raising. A `fn` signature in a
Rust sidecar or interface file that takes or returns a tuple is refused:
tuple program values are T2.

### T2: tuple program values

Status: the first increment is implemented: tuple program values, the
`split_at` migration and `fn` signatures. The second increment is
implemented: shared-reference components and the `enumerate` pair. The
`assert_eq!` pair is not migrated yet (below).

A Rust program value of a tuple type is the T1 datatype value. The Rust
importer gives tuple locals, fields and results `ProgramType`s of the tuple
datatype, lowers a tuple aggregate to the constructor and a field read
`t.0` to the projection, and drops the special cases: `split_at`'s
`MirLocalId::SliceComponent` and `slice_pairs` (`charon/split_slices.rs`),
`enumerate`'s pairs (`charon/enumerate.rs`) and the `assert_eq!` borrow
pairs (`unpair_borrows` in `charon/panics.rs`). A `fn` signature then
accepts a tuple, and the T1 refusal is removed.

```text
Design check
- Part: frontends (fast) for the importer, the Rust `fn` signature parser
  and typed method resolution; evaluation (fast) for one read.
- Why this part: a tuple program value is a value of the T1 datatype, which
  the kernel already carries in a program local, constructs, compares and
  matches, as it does a Rust enum's value.
- Fast: the importer maps a tuple type, aggregate and field read one to
  one, in time linear in the written tuple. Evaluating a component read of
  a tuple whose constructor is not known evaluates the contract projection
  `match t { (_0, _1) => _i }` once, the spec match evaluation a contract's
  `t.i` already performs; it reads no index and grows with the arity only.
  No scaling test: no operation's work grows with anything but the tuple.
- Slow: none.
- Fact-stable: lowering reads no facts for tuples; a field read lowers to
  the same `EnumField` term whatever the facts.
- Failure: a tuple of other than integers, `bool`s, shared slices and
  shared references to integers in a body, and a tuple of other than
  integers and `bool`s at a function boundary or in a sidecar `fn`
  signature, are refused with the reason.
```

What the increment does:

- **Types.** The importer reads a builtin tuple of arity 1 to 12,
  `(usize, &[u8])`, as `Type::Tuple`; the empty tuple stays `()`. Its kernel
  type is the T1 datatype `(tuple)n` at the components' program types
  (`surface::tuples::program_kernel_type`), the same type a contract's
  `(u32, u32)` lowers to, so a program tuple and a specification tuple are
  one type. A component is an integer, a `bool` or a shared slice.
- **Values.** A tuple aggregate, `(x, y)`, is the constructor
  (`Expression::TupleConstruct`), and a field read, `t.0`, is the
  datatype's field (`Expression::TupleField`, the kernel's `EnumField`). A
  tuple local is declared, assigned and copied whole as an enum local is;
  one the source does not name has a `LocalBindingId::tuple_temporary`
  identity, which replaces the slice-component identity.
- **Projection of an unknown tuple.** Reading a field of a value of a type
  of one variant whose constructor is not known, a tuple parameter's `p.0`,
  evaluates the projection match, the value a contract's `p.0` is, which
  raises as `p.0`. Before this, a field of a one-variant value was read
  only once a variant test had split it, so a one-variant Rust enum read
  without a `match` was refused; that read now succeeds the same way.
- **`split_at`.** `bytes.split_at(mid)` is `SliceSplitTuple`, which assigns
  its destination the tuple of the two halves. Where the source
  destructures the pair at once, `let (left, right) = bytes.split_at(mid)`,
  the halves are still bound directly (`SliceSplit`), as before, so those
  proofs' states are unchanged. A retained pair, `let pair =
  bytes.split_at(mid); pair.1.len()`, is a tuple local; `pair.1` is its
  field.
- **Signatures.** A sidecar `fn` takes and returns a tuple of integers and
  `bool`s, `fn swap(p: (u32, u32)) -> (u32, u32)`, and its contract reads
  `p.0` and builds `(p.1, p.0)`. A tuple holding a slice or another tuple
  at a function boundary is refused in the importer and in the signature.
  `design/charon-trial/tuples/` checks construction, copies, destructuring,
  parameters, results and `bool` components.

Known raise-lower findings on `design/charon-trial/tuples/tuples.click`: 2
`unraised` and 12 `differs`, all facts the smart tactics derive over a
retained projection of the symbolic parameter (`to_integer(p.0) >= ...`,
raised as `(p.0 as u32) >= ...`, and a tuple equality of projections). The
same `first` and `larger` written with a one-variant Rust enum, `enum Pair {
P(u32, u32) }`, and contract matches report the same 12 `differs` and the
`unraised` comparison (the base verifier refuses that program: it read a
one-variant enum's field only after a variant test). They are the retained
`match` raising defects T1 records, not tuple spellings. The existing
`split_at`, `enumerate`, slice-iterator, panic and core-method fixtures
report the same audit counts as before the change.

The second increment:

- **Reference components.** A component may be a shared reference to an
  integer, `(k, &xs[k])` or `(&y, flag)`: a plain address that owns
  nothing, the kernel pointer type a Rust `&T` lowers to, so no
  contract feature is new. The unnamed temporary rustc holds such a borrow
  in, written once and moved at once into the aggregate that follows it, is
  that component's operand (`fold_tuple_borrows`), as a constructor's
  reborrow is. A mutable reference component is refused.
- **`enumerate`.** The `Some` of an enumerated slice iterator's
  `Option<(usize, &T)>` holds the tuple `(index, &x)`:
  `(option as Some).0` is `SharedArrayOptionElement`, as a slice
  iterator's element is, and its components `.0.0` and `.0.1` are
  `TupleField`s of it. `EnumerateOptionIndex` and the element reading of
  `.0.1` are gone. A loop that destructures the pair at once, `for (i, x)
  in xs.iter().enumerate()`, still binds `i` and `x` directly in `next`,
  so those proofs' states are unchanged; a loop that keeps it, `for entry
  in ...`, binds the tuple, which the retained `Option`'s storage (its tag,
  element address and index) builds when read, and `*entry.1` reads its
  element. No proof-visible spelling changes.

Known raise-lower findings: `design/charon-trial/enumerate`'s
`last_index` and `last_pair` report the same 5 and 9 findings as before;
the new `last_entry` reports 9, the counts the same function written with
a destructuring `(_i, word)` pattern reports (pre-existing comparison,
address and implication raising defects). The new `tuples` functions
report none; `panics`, `slice-iter` and `split-slices` are unchanged.

Left for later increments:

- `assert_eq!`'s `(&x, &y)`: `unpair_borrows` still removes the pair of
  borrows. Its operands are usually parameters or unnamed temporaries,
  `assert_eq!(x % 2, 0)`, and a borrow of a scalar parameter is refused
  ("only reference-backed Rust places can be borrowed"); keeping the pair
  would make each operand memory-backed storage read through the
  component's address, which changes every `assert_eq!` proof's state.
  Migrating it needs borrows of scalar parameters and temporaries first.
- A component borrowing a scalar parameter, `(&x, flag)` for a parameter
  `x`, is refused for the same reason; a local, `let y = x; (&y, flag)`,
  is accepted.
- Nested tuple components, enum components without a loan and
  tuple parameters containing sized references. T3 admits shared and
  mutable slices at a function boundary. A returned tuple can also
  contain [independent loans](generics.md), including an enum with
  one borrowed field. Each such component carries its own origin and
  expiry through its position in the tuple.

### T3: `split_at` as a library contract

Status: implemented for shared `split_at` and for `split_at_mut`.

`<[T]>::split_at` on a shared byte slice is a call of the library's
`slice::split_at<T>` (`library/rust/core.interface.click`), mapped by a
name-table entry (`standard_library::LIBRARY_FUNCTIONS`) and an identity
check of the resolved core method (`charon/split_slices.rs`), as
`slice::swap<T>` is:

```text
fn slice::split_at<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}
```

A shared slice owns nothing, so no contract feature is new: the contract
names no resource, the call reads no memory and lends none, and a read
through a half uses the caller's `views` of the receiver. The importer's
special case is gone: `SliceSplit`, `SliceSplitTuple`, the
`bind_split_slice_results` peephole and the lowering's `split_halves` and
`slice_split_slots`. The call's result is the tuple local Charon names;
`let (left, right) = bytes.split_at(mid)` reads its two components, a
retained pair copies whole, and a function may return the pair.

```text
Design check
- Part: frontends (fast): the Rust importer's name table and identity
  check, the sidecar `fn` signature parser, and constructor type inference.
  No kernel, fact-store, decision or search change.
- Why this part: `split_at` is a library call with a contract, which every
  core method already is; a tuple of shared slices is the T1 datatype at
  slice types, which the kernel already represents.
- Fast: the identity check reads the callee once; the call is an ordinary
  contract call. Inference substitutes a generic call's `Slice<T>` result
  once per call, as it does a `T` result. No index is read and no scan is
  added; no scaling test, as no operation's work grows with anything new.
- Slow: none.
- Fact-stable: lowering reads no facts; the call lowers to the same call
  whatever the facts. A field read of the call's result selects the
  constructor the contract states, as for any enum value.
- Failure: `str::split_at`, a split of a slice of other than integers, and a
  tuple holding `&str` or another borrow at a function boundary are
  refused with the reason.
```

Changes outside the importer:

- **Signatures.** A sidecar `fn` and the importer's function boundary take
  and return a tuple whose components are integers, `bool`s and shared
  slices, `-> (&[u8], &[u8])`. A mutable slice and `&str` are
  refused.
- **Inference.** A generic specification function whose result is
  `Slice<T>`, `click::rust::slice::subslice<T>`, now gives a call the slice
  of the argument's element type, `Slice<uint8>`, in constructor inference
  and in contract type checking; before, the declaration's own `Slice<T>`
  leaked into a tuple constructor's type, so `(s[..mid], s[mid..])` lowered
  to no path in a program contract (`T*` results were already excluded).
- **Array receivers.** A shared array coerced to a slice as a call's first
  argument, `bytes.split_at(1)` on a `&[u8; 4]`, is that argument's
  operand (`fold_slice_coercion_operands`), as it already was for a call's
  sole argument and for the old split statement.

Not done:

- A body cannot read a slice component of a tuple whose constructor is not
  known, `p.0` of a parameter `p: (&[u8], &[u8])` (step "no single
  evaluation path"): the one-variant projection match has no retained form
  for a slice-valued arm (kernel `AlgebraicMatch` evaluation takes only
  machine, `bool` and algebraic arm values), and a contract's `p.0.len()`
  of such a parameter does not type check ("cannot infer type argument T
  for function `click::rust::slice::len`"). The `split_at` contract states the result's constructor, so
  its field reads select the halves and never need it. For the same reason
  the contract is written `result == (s[..mid], s[mid..])`, not
  `result.0 == s[..mid]`.
- `str::split_at`.

Spellings: no sidecar changed. The halves keep their source names, and
`examples/rust-split-at`, `design/charon-trial/split-slices` and
`design/charon-trial/tuples` verify unchanged. The `adler2` incremental and
resumed clients fail on master and here alike, before verification, on
their old pointer spelling of a slice local (`prefix + k`).

What users see: an unproved midpoint is now the library contract's
precondition, `precondition clause 1 of slice::split_at<u8>`, where it was
the labeled `Rust split_at panic check`; verification reports the call
among the caller's assumptions as `Rust core: slice::split_at<u8>`.

#### `split_at_mut`

`<[T]>::split_at_mut` on a mutable byte slice is a call of the library's
`slice::split_at_mut<T>`, by the same name-table entry and identity check
(the method name selects the receiver's mutability):

```text
fn slice::split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}
```

It has no ownership clause, and needs no per-component ownership: a Rust
reference is the address of the place it borrows and rustc has checked the
borrows, so a half is the address and length of a sub-range of the
receiver, as a mutable slice local is. A write through `left[i]` writes
`s[i]` and one through `right[j]` writes `s[mid + j]`, under the caller's
existing `owns *s`; passing a half to a callee that `owns *x` lends that
sub-range of what the caller holds, as any call lends a sub-range of an
owned slice. The call itself reads and writes no memory.

```text
Design check
- Part: frontends (fast): the importer's identity check and function
  boundary, the tuple component types of the Rust lowering, and the sidecar
  `fn` signature parser. No kernel, fact-store, decision or search change.
- Why this part: a mutable slice is the same wide value as a shared one
  (`Pointer(Slice(T))`), declared non-constant. A tuple of two is the T1
  datatype at that type, which the kernel already represents.
- Fast: the identity check reads the callee once; the call is an ordinary
  contract call; a component's type is chosen once per tuple type. No index
  is read and no scan is added; no scaling test, as no operation's work
  grows with anything new.
- Slow: none.
- Fact-stable: lowering reads no facts; the call lowers to the same call
  and its halves to the same field reads whatever the facts.
- Failure: a split of a slice of other than integers is refused with the
  reason.
```

Changes outside the identity check: a tuple component may be a mutable
slice, in a body (`tuples::component_type`, and a component read in place
by `slice_parts`), at the importer's function boundary
(`boundary_tuple`) and in a sidecar `fn` signature, whose refusal now
names `&str` and other references only.

What users see: `split_at_mut` on a byte slice is accepted, reported as
`Rust core: slice::split_at_mut<u8>`, an unproved midpoint is that
contract's precondition, and a sidecar `fn` may take and return tuples of
mutable slices. No existing spelling or message changes beyond the `fn`
signature refusal, which no longer lists a mutable slice.

#### Retained halves

A retained pair's halves are its components wherever the body reads them:
`let pair = bytes.split_at_mut(mid); pair.0.len()`, `pair.1[0]` of a
shared or a mutable pair, and a write `pair.1[0] = 7`.
`design/charon-trial/split-slices/retained.rs` checks a length and an
element of each shared and mutable half and a write through a mutable
half. These were refused with "an unnamed compiler local requires storage
with no supported identity": to dereference a component, rustc copies it
into an unnamed temporary first (`_t = copy pair.0; _r = &(*_t);
len(move _r)`, `(*_t)[i]`), and that temporary had no binding. Only a
shared half's returned length was read, by a peephole in
`fold_returned_slice_lengths`, which this replaces.

The importer now names that temporary's reads as the component place the
source spells (`bind_component_places`): a slice temporary written once by
a copy of a tuple component, `pair.0` or `t.0.1`, whose every other
mention is a later assignment or the terminator of the same block, with
nothing between that writes the tuple, borrows it or ends its storage, is
`pair.0` at each read, and the temporary is gone. The reborrow is then the
lowering's reborrow of a component (`slice_parts`), the index a component
read in place, and a write's target `pair.1[0]`. The kernel gives
`as_ptr()` of a component its element type from the tuple's declared type
(`program_expression_field_type`), as it does for a slice local, so an
element read steps by the element.

```text
Design check
- Part: frontends (fast) for the importer pass and the lowering's
  reborrow; evaluation (fast) for the static element type of a field.
- Why this part: the temporary is an artifact of rustc's dereference, not
  a source local, and the component it copies is a value the kernel
  already holds and projects; no new term, fact or rule.
- Fast: the pass counts each slice temporary's mentions once over the
  body, then for each copy scans its block only until its last read. The
  field type reads the tuple's declared type once per read. No index is
  read; no scaling test, as no work grows with anything but the block and
  the tuple.
- Slow: none.
- Fact-stable: the pass and the lowering read no facts; a read lowers to
  the same field read whatever the facts.
- Failure: a temporary read in another block or after a write to the tuple
  keeps its local and is refused as before.
```

What users see: the programs above verify. No sidecar or diagnostic
changes; `copies.rs`, whose `copied.1.len()` the old peephole read, has the
same proof states (the raise-lower, fact-stability and expansion audits
report the same counts before and after).

#### Slices of other integer elements

`<[T]>::split_at` of a `&[u32]` and `<[T]>::split_at_mut` of a `&mut [i64]`
call the library's `slice::split_at<u32>` and `slice::split_at_mut<i64>`:
the identity check accepts a split at any integer element, the receiver
and halves at the type a slice parameter of that element has
(`Pointer(Slice(T))`), and refuses any other element.

The importer was not what refused them past the identity check. A
reborrowed `&[u32]` already passes on as a call argument whole, as for
any callee (`design/charon-trial/scalar-slices`). The gap was in the
lowering: a tuple's slice component was taken apart in place only when it
was a byte slice (`tuples::slice_component`), so a half of a `&[u32]` pair
reached the slice-local case and was refused ("slice values must be local
slice references"). A component that is a slice of another integer is now
read in place at its element (`tuples::scalar_slice_component`, an arm of
`indexed_parts`), as a slice local of that element is, and its index check
is the slice's.

```text
Design check
- Part: frontends (fast): the importer's identity check and the Rust
  lowering of a tuple component's data pointer and length. No kernel,
  fact-store, decision or search change.
- Why this part: a half of a `&[u32]` is the T1 tuple's component at a
  slice type the kernel already represents; reading it in place is what a
  byte component and a `&[u32]` local already do.
- Fast: the component's element is read once from the tuple's type; no
  index is read and no scan is added; no scaling test, as no work grows
  with anything new.
- Slow: none.
- Fact-stable: lowering reads no facts; a component lowers to the same
  data pointer, length and element whatever the facts.
- Failure: a split of a slice of other than integers is refused with the
  reason.
```

What users see: these splits verify, reported as `Rust core:
slice::split_at<u32>` or `slice::split_at_mut<i64>`. The refusal of a
non-byte split, "split_at_mut of a slice of other than `u8`", is now
"split_at_mut of a slice of other than integers"; a slice parameter of a
non-integer element is refused before it is reached, as before. No sidecar
or other message changes.

#### Lending both halves without a proof

`lend_halves` in `design/charon-trial/split-slices/mutable.click` passes
each half to `set_first(x: &mut [u8])`, which `owns *x`, and claims
`bytes[0] == 3` after the second call. It first needed a ten-line frame
argument. It now verifies with no written proof.

The cause was not the right half's address. The second call's write set
is spelled over `bytes.as_ptr() + mid`, the same address form as the C
call `set_first(p + mid, len - mid, 4)`. In both languages the kernel's
one-hop walk does not frame `bytes[0]` across that call. The write set's
bounds are 64-bit, so the forward-offset rule declines it. The caller kept
`bytes[0..mid]`, but its residual has a second member with the same base,
the empty `bytes[mid + (len - mid)..len]`, so the kept-range lookup, which
selects only a unique member, finds none. The C analog verifies through
the implicit closer instead. The closer's recorded-footprint preservation
(`try_store_read_rewrite`) proves the call's written range separate from
`p[0]`, then the footprint, and preserves `p[0]` across the call. For
`lend_halves` that search never reached the call, for two reasons:

- It chains footprints back from the current memory, and it requires the
  newest region's exit memory to be that memory. At a function's exit the
  locals' lifetimes have ended after the last region. Any local breaks
  the chain. The plain-C reproduction is a `uint64 rest = len - mid;`
  local passed as the second call's length
  (`mdtests/a_byte_the_caller_kept_survives_a_lent_call_before_its_locals_end.md`).
- It considers only the newest eight recorded points. Each region records
  three points (entry, effect, exit), and a Rust call is followed by five
  write-free regions, its operands' storage markers. So the call was
  outside the window.

The closer now starts a single cell read at the region whose memory the
kernel names the read in. One index lookup by the read's own point
(`RecordedStates::point_naming_read`) selects the newest recorded point
with that memory. A bounded run of at most 32 write-free regions before it
(complete, empty footprint, same memory before and after) is stepped back
over to the region that wrote. The endpoint starts at that region's exit
memory, so no lifetime end or no-op region needs its own preservation. The
final `known` checks that the read at the current point is the read at
that exit. A footprint member whose bounds are not current C expressions
in the current state is raised as a saved descriptor,
`memory(base[i..j])`. Examples are the dead local `rest`, spelled
`at(region(1).exit, rest)`, and the `right.len()` call result
`region(37).result`. With a current base the parser reads that form back
only for current bounds, so `click expand` wrote text that did not parse.
The member's base is now spelled at the exit of the region whose footprint
it is, the existing saved-base form whose bounds stay in the surrounding
state:
`separate(memory(at(region(41).exit, ((bytes.as_ptr() + mid) as (uint8 *)))[0u64..region(37).result]), memory(bytes.as_ptr()[0]))`.
A current descriptor, a single cell, or a base that already reads back
(`at`, `old`, a recorded pointer source; `parser::saved_memory_base_reads_back`)
is unchanged.

```text
Design check
- Part: smart tactics (slow): the implicit closer's recorded-footprint
  preservation, `try_store_read_rewrite`, and the member spelling of
  `try_memory_footprint_separation`. No kernel, fact-store, decision,
  memory-walk or lowering change.
- Why this part: preserving a read across a call is a choice of which
  region and separation to cite, and an explicit proof can state it
  (`separate`, `close()`). The fast walk stays one hop and its kept-range
  lookup still refuses an ambiguous bucket.
- Slow: runs under the closer's existing budgets. The start is one
  `point_naming_read` lookup plus at most 32 footprint lookups (one
  deterministic work unit each), and then the existing eight-point window.
  A miss leaves the goal unproved with the closer's existing failure.
  Expansion writes the same steps as for the C analog:
  `have separate(<written range>, memory(bytes[0]))`, `have
  separate(region(N).footprint, memory(bytes[0]))`, and `have
  at(region(N).exit, bytes[0]) == at(region(N).entry, bytes[0])` by
  `close()`. All of these are existing explicit syntax. A written range
  with non-current bounds gets its base spelled at its region's exit,
  `memory(at(R.exit, base)[i..j])`, which the parser reads back.
- Fast: none.
- Fact-stable: no lowering change; `scripts/audit.sh fact-stability` on
  `mutable.click` reports 0 failing before and after.
- Failure: unchanged. A refused separation or preservation leaves the
  ensures unproved with the closer's existing message.
```

On `mutable.click` the expansion audit reports 0 failing. The raise-lower
audit's one entry for `lend_halves`, a `region(11).result` polarity, is the
same before and after this change.

#### Returning a kept half's element after a lent call

`lend_retained_right` in `retained.click` (and its `i64` twin in
`widths.click`) lends `pair.1` of `let pair = bytes.split_at_mut(mid)` to
`set_first` and returns `pair.0[0]`, claiming `result == old(bytes[0])`.
`lend_right_read_left` in `mutable.click` is the destructured form,
`left[0]` after `set_first(right, 4)`. Both were refused with the goal
`at(<state A>, bytes[0]) == old(bytes[0])`, `<state A>` the memory after the
call. Neither the retained component nor its address was the cause: the
explicit chain `click expand` now writes for `retained.click`

```text
have separate(memory(at(region(23).exit, ((bytes.as_ptr() + mid) as (uint8 *)))[region(27).result..region(19).result]), memory(bytes.as_ptr()[0]))
have separate(region(23).footprint, memory(bytes.as_ptr()[0]))
have at(region(23).exit, bytes[0]) == at(region(23).entry, bytes[0]) by preserve
```

closes each link with `close()`, and `at(region(23).entry, bytes[0])` reads
the entry byte, since the pair's declaration writes no part of `bytes`.

A goal naming `result` against an entry read is closed by the implicit
closer's indexed read preservation (`try_indexed_read_preservation`), not
by `try_store_read_rewrite`, which needs a read compared with a literal or
a local. That search tried only the newest eight recorded points, the
window `try_store_read_rewrite` used before it started at the read's
region. A Rust call is followed by its operands' storage markers, and the
return's index and bounds check come before it reads `pair.0[0]`, so the call was
outside the window; in the C analog, `return p[0]` directly after the
call, it is inside it.

The search now starts the same way, at the region whose recorded point the
kernel names the returned read in (`region_naming_returned_read`). Both
sides of `result == old(bytes[0])` are reads; the entry read is named at
function entry rather than at a region, so the one side named at a region
selects it, and the same bounded step back over write-free regions reaches
the call. The rest of the search is unchanged and the recent points follow.

```text
Design check
- Part: smart tactics (slow): the implicit closer's indexed read
  preservation for a returned read. No kernel, fact-store, decision,
  memory-walk or lowering change.
- Why this part: choosing which region to preserve the read across is a
  search, and an explicit proof states it with `separate` and `close()`.
- Slow: runs under the closer's existing budgets: one `point_naming_read`
  lookup per side and at most 32 footprint lookups, one deterministic work
  unit each, then the existing eight-point window. Expansion writes the
  existing chain above. A miss leaves the goal unproved with the closer's
  existing failure.
- Fast: none.
- Fact-stable: no lowering change; the fact-stability audit reports 0
  failing on `mutable.click`, `retained.click` and `widths.click` before
  and after.
- Failure: unchanged.
```
