# Generics architecture audit

**Substitution works across all four languages.** The audit found three
gaps at the Rust call boundary. The follow-ups below cover the caller's
type parameters, consuming contracts and returned loans. Preservation of
reads across function exit is a separate problem, visible even in C.

**The trust report also misses some imports.** A C, C++ or Rust function
with only a consuming clause can use an unchecked helper without the
usual notice. [The reporting control](#what-an-assumption-means) shows
how to distinguish this from a failure to check the helper when requested.

## Design check

The audit adds no verifier rules. The recommendations about contract
selection and memory transitions concern the fast part because they
determine semantics even with proof search disabled. Reporting should
use the dependencies recorded by verification.

- Look up the declaration and the selected type and value slots by identity.
  Look up each returned loan by the call and result path. Read an exit's
  retirement effects from the producer of that transition. A consumer
  should need neither a search over definitions nor a walk over past stores.
- Keep representations and effect selection independent of proof facts.
  Use facts to justify bounds, ownership and separation. Require a missing
  contract or an unproved preservation premise to fail at its use.
- Keep the slow part unchanged. A successful expansion should replay as
  explicit calls, resource operations and endpoint equalities. For a future
  change, measure deterministic work with 0, 16 and 256 unrelated methods
  or prior stores, then with 1, 16 and 256 selected result fields or retired
  objects. Expect fixed lookup costs up to indexing factors and work
  proportional to the selected output and transition.

## Why a small example took several steps

Two tests make the [design](generics.md#one-contract-many-instances)
concrete.

- **Change the element type.** Substituting `Drain` for `T` should
  supply its representation, ownership and selected operations to
  the same rules for a vector.
- **Hide the helper.** With the same complete public contract and type
  arguments, the caller should owe the same preconditions and receive
  the same facts and permissions. Whether the implementation was checked
  or trusted belongs in the trust report.

Follow one `Drain` through a vector.

1. [`push`](../library/rust/core.interface.click) takes the vector owner
   and `T(d)`, then returns the updated owner. The verifier needs the
   value of `d`, even when its fields live in separate physical cells.
2. [`&mut v[i]`](../library/rust/index.interface.click) suspends that
   owner. The borrower gets the element cell and what its value owns.
   Expiry takes those back and restores the vector at the saved index.
3. Returning the reference from a helper moves expiry into the caller.
   The index must cross the interface, and the element's value must
   survive cleanup of the helper's private frame.

All three steps need to agree on what a `Drain` value means. The
requirements on expiry and private storage also apply to scalars.
Much of the repeated work comes from reconstructing these connections
in several places. [The repair order](#what-to-change-first)
separates the shared rules from the source-specific decisions.

## Five tests of the design

| Question | Result | Decisive observation |
| --- | --- | --- |
| Does a type have one account of value, storage and ownership? | Partial | The same record can be read through a place or a constructor. Several consumers still reconstruct the connection. |
| Can callers rely on contracts alone? | Yes for the tested calls | Hiding a Rust helper preserves move, swap and vector push proofs. Imported [cleanup contracts](#what-survives-moving-a-destructor-contract) and [returned permissions](#publishing-the-origin) now preserve the caller's obligations too. |
| Do all memory changes expose usable effects? | Partial | Ordinary call and statement footprints work. The final retirement of private storage can fall outside the endpoints used for equality. |
| Can a generic body use just its declared capabilities? | Strong within the supported fragments | Missing bounds, laws and cleanup requirements fail. [Trust follows the declaration](#what-an-assumption-means) and the operations selected for the instance. |
| Can a new generic library type use existing rules? | Depends on its protocol | A type can reuse the indexed collection protocol. A new kind of operation still needs an expressible contract and a source binding. |

## What already composes

[Binding](../src/surface/parser/contract_bindings.rs) distinguishes type
slots, value slots, local binders and literal names such as fields.
[Contract types](../src/surface/parser/contract_types.rs) and the
[resource worklist](../src/surface/parser/generic_resources/composition.rs)
substitute through nested applications. In disposable copies of the
[Click](../mdtests/generic_resource_composition.md),
[C](../mdtests/generic_resource_composition_c.md) and
[C++](../mdtests/generic_resource_composition_cpp.md) tests, renaming
`ticket` and then inserting another `Option` in its argument worked in
each language. Requesting the [wrong payload](../mdtests/generic_resource_composition_cpp_wrong_payload.md)
still fails. Equal sizes do not grant interchangeable permissions.

| Client | What chooses the operation or permission? | What stays specific to the language? |
| --- | --- | --- |
| Pure Click | The binder, the selected bound instance and its laws | A logical value requires no storage. An operation can remain abstract. |
| C | The sidecar explicitly selects a resource or names a callback contract. | [Two slots](../mdtests/c_generic_resources_optional_pointer.md) can store identical `int*` bits and have different rights to free them. C code need not have source type parameters. |
| C++ | A [class template](../mdtests/cpp_generic_resource_checked_once.md) can be checked with abstract `T`. Instantiations use the compiler's types. | [A moved-from slot](../mdtests/cpp_generic_slot_optional_pointer.md) still has a destructor. Both objects must have valid states. |
| Rust | Nominal source types, the selected operation and its instantiated contract | A move can leave a place uninitialized. A borrow can suspend and later restore permission. The compiler supplies the points where cleanup runs. |

The [dispatch example](../examples/trait-dispatch/README.md) exercises
a C function pointer, a C++ virtual method and a Rust trait object. A
pure operation describes a result. The method contract also accounts
for a write. The [read-only](../mdtests/generic_callback_read_only.md)
and [wrong-effect](../mdtests/generic_callback_wrong_effect.md) controls
distinguish the two obligations. In [ordered-keys](../examples/ordered-keys/README.md)
the ordering law is shared, while Clang selects an overload for each
configured C++ specialization. Checking a template once is appropriate
only where the evidence it needs is actually abstract.

### Capabilities and destructors

[`duplicate<T: Copy>` and `discard<T>`](charon-trial/owned-generics/owned.click)
can coexist. `T` is local to each declaration.
[Bounds](../src/surface/bounds/instances.rs) can require another instance
at an immediate argument. Replacing the imported bound in the
[conditional instance test](../mdtests/bound_conditional_instance.md)
with `bound Permit<T> { predicate valid(value: T); }` and renaming its
uses proved the same three theorems, including `Maybe<Maybe<Flag>>`.
Removing `Permit<Flag>` failed instance selection. Removing `done(x)`
from the nested theorem left a real proof obligation.

The [value bounds](../src/surface/generics.rs) include built-in rules for
`Copy`, `TrivialDrop` and `Packable`.
For Rust, the [library](../library/rust/effects.interface.click) connects
`Destruct::ready` to `requires(Destruct::drop_glue)`. The
[adapter](../src/surface/parser/rust_drop_contracts.rs) knows the consuming
operation. [Selection](../src/surface/parser/rust_drop_contracts/projection.rs)
uses the nominal receiver, the declared contract or the immediate
structural children. The predicate states value requirements.
[Ownership remains a separate premise](../mdtests/bound_predicate_requires_ownership.md).

Varying only the contracts in [destructor-effects](charon-trial/destructor-effects/values.click)
isolates the source of each requirement.

| Change | Result |
| --- | --- |
| Remove `requires Destruct::ready<T>(x)` from `discard` | Its call to `mem::drop<T>` lacks the precondition. |
| Add the same requirement to `pass`, whose body only moves `x` | `relay` now owes readiness of the live entries of `Vec<Option<Cleanup<T>>>`. |
| Give `clear` the vector owner alone | The call to `discard` lacks readiness. |
| Replace `clear`'s expanded guard by `Destruct::ready<Vec<Option<Cleanup<T>>>>(v)` | The proof succeeds. |

The contract controls the obligation. A new keyword for dropping
values would duplicate this mechanism.

## What the caller knows

The original audit used the following comparison. Keep the Rust source
fixed. Put the helper contract in the sidecar,
then move it to an imported `api.interface.click`, leaving the caller
unchanged. In the final run also request `verify ops::helper;`.

| Helper used by a caller | Local definition | Imported, opaque | Imported, verification requested |
| --- | --- | --- | --- |
| `u32` identity, generic identity used at `u32`, `Vec<u32>::push` wrapper | Pass | Pass, interface trusted | Pass |
| Shared getter returning `&v[i]` | Pass | No recoverable origin | Missing returned loan interface |
| Mutable getter returning `&mut v[i]` | Pass | No recoverable origin | Missing returned loan interface |
| Same mutable getter with explicit `element_loan` and cell clauses | Pass | No recoverable origin | Rejected parsing the generic resource clause |

For example, use crate `ops`, capture root `ops::caller` and the following
source. Both getters require `i < v.len()`. The shared caller reads the
value. The mutable helper promises `*result == old(v[i])`. Its caller
requires the same bound and proves `v[i] == n`.

```rust
pub fn helper(v: &mut Vec<u32>, i: usize) -> &mut u32 { &mut v[i] }
pub fn caller(v: &mut Vec<u32>, i: usize, n: u32) { *helper(v, i) = n; }
```

The explicit variant adds `owns *v`, consumes the vector owner and
produces `element_loan<Vec<u32>, u32>(v, i, result, old(*v))` and
`*result`. It also promises `*v == old(*v)` at return.
The opaque cases failed during import, before an ordinary precondition
proof. None showed a caller receiving an invalid permission.

A second experiment isolates the information missing from the text.
Give both helpers the same written contract.

```text
fn ops::helper(v: &mut Vec<u32>) -> &mut u32 {
    requires 1u64 < v.len();
    ensures *v == old(*v);
}
```

With `&mut v[0]` as the body, `*helper(v) = n` proves `v[0] == n`.
Changing only the body to `&mut v[1]` makes that claim fail and
`v[1] == n` pass. When the explicit loan is pinned to slot zero,
the slot-one implementation fails **inside the helper**. The proof
has a loan for one and needs the loan for zero.

[Origin resolution](../src/languages/rust/lowering/returned_loans.rs)
traces compiler blocks once per relevant definition or instance. It
builds a [typed description](../src/languages/rust/loans.rs) shared by
[contract generation](../src/surface/parser/rust_generic_functions/returned.rs)
and [expiry](../src/languages/rust/lowering/moves/loans.rs). The
description explains why the inferred local contract changes.

### Publishing the origin

[Returned permissions](../docs/reference/rust.md#publishing-a-returned-loan)
supply the description independently of the implementation. Add these
clauses to the previous contract.

```text
owns *v;
consumes Vec<u32>(*v);
produces element_loan<Vec<u32>, u32>(v, 0usize, result, old(*v));
produces *result;
```

Both local and imported callers can prove the write to slot zero. With
the slot-one body the assumed caller still passes, and checking the helper
rejects its origin. Omitting the permission from the interface fails with
or without `verify`. A local definition can still infer the opening.

The [caller tests](../tests/examples.rs) use
[`Vec<Option<Box<T>>>`](charon-trial/returned-elements/slots.click).
One caller reads a shared slot. Another takes a value, recovers the
vector and proves preservation of every other slot. Replacing the
vector owner with just the header fails at that call in all three modes.
[Observed inputs](charon-trial/observed-origins/ranges.click) and
[several result fields](charon-trial/loan-groups/slots.click) use the
same binding, including when an intermediate function reorders the
parameters or the callee changes the vector used to compute the index.

### What happens to the caller's type parameter

A follow-up on `42416b79a8` found a separate failure before proof
checking. In a copy of [owned-options](charon-trial/owned-options/slot.click),
move only the contract of `owned_options::forward<U>` to
`api.interface.click`. Import it from `slot.click` and leave the Rust
source and locked capture unchanged. Run `click verify --locked slot.click`
with and without `verify owned_options::forward;`.

On that revision the local version passed and both imports rejected
`T` as an unsupported argument of `Box`. The interface declares `U`.
Only the caller `pass<T>` declares the `T` in `U = Box<T>`. Looking for
binders in the interface missed that [caller binding](generics.md#what-a-caller-can-use).

[Specialization](../src/surface/parser/rust_generic_functions.rs) now
retains the free parameters of each selected argument for the
[resource elaborator](../src/surface/parser/rust_type_resources.rs).
The [regression](../tests/examples.rs) `imported_contract_keeps_the_callers_type_parameter`
checks all three placements. With `ensures result == slot;` the same
caller verifies in each. With only `ensures true;` each fails at the
caller's equality goal. To exercise a capture that lacks the body
entirely, run `click capture slot.click` after moving the contract.
The assumed capture has an opaque `forward` and a body for `pass`.
After adding `verify owned_options::forward;`, recapture to check
both bodies.

### What survives moving a destructor contract

In the original audit, moving just one of `pass<T>`, `swap<T>` and `discard<T>` from
[the same sidecar](charon-trial/destructor-effects/values.click) to a local
interface preserved the first two proofs at `Vec<Option<Cleanup<T>>>`.
The third reported a missing consuming contract for `Cleanup<T>`.
Requesting verification of the imported helper gave the same refusal.

The reduced Rust source needs no custom destructor.

```rust
pub fn discard<T>(x: T) { drop(x); }
pub fn caller(v: Vec<u32>) { discard(v); }
```

Use `destructor_effects::caller` as the capture root. Both files import
`click::rust::vec`. The caller requires `Destruct::ready<Vec<u32>>(v)`.
Put this declaration first in the sidecar, then in the interface.

```text
fn destructor_effects::discard<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
}
```

| Argument at `discard` | Local | Imported before linking |
| --- | --- | --- |
| `u32`, `Option<T>`, `Box<T>`, `Option<Box<T>>` | Pass | Pass |
| `Vec<u32>`, `Vec<T>`, `Vec<Option<Box<T>>>` | Pass | Missing consuming contract for the vector |
| `Cleanup<T>`, `Option<Cleanup<T>>` | Pass | Missing consuming contract for `Cleanup<T>` |

The [linker](../src/surface/parser/rust_interfaces.rs) now keeps the
declarations in their original scopes and brings reachable program
contracts together before [specialization](../src/surface/parser/rust_drop_contracts.rs).
The [selector](../src/surface/parser/rust_drop_contracts/projection.rs)
can follow the separate consuming operation for the vector and the user
destructor, including when only the caller mentions that type.
The [regression](../tests/examples.rs) `imported_discard_uses_the_selected_consuming_contracts`
exercises both dependencies in a single call. Removing the caller's
readiness requirement fails at the same child guard with a local,
assumed or checked contract. In
`checking_discard_keeps_its_imported_destructor_dependency` the consuming
operation comes from a second interface. Checking `discard` discharges
the first assumption. The caller still trusts the second interface.

### What an assumption means

For `helper<T: Copy>(x: T, y: T) -> T` returning `y`, a false promise
`result == x` failed in the local definition and when explicitly checked.
The opaque caller relied on the trusted file as requested. Conversely,
a helper returning `x` with only `result == x or result == y` never let
the caller conclude `result == x` in any of the three modes.

There is a reporting defect independent of generics. Use this C source.

```text
void consume(int* p) { *p = 3; }
void caller(int* p) { consume(p); }
```

Put `void consume(int* p) { consumes *p; }` in `api.interface.click`.
Import it from a sidecar verifying the source and give `caller` only
`consumes *p;`. Whole-file verification prints `1 selected proof verified`
without `trusts 1 interface file`. Targeting `--trace-proof caller`
shows both the call and the trust notice. Adding just `ensures true;`
to the caller also restores the notice. The same postcondition control
reproduces with C++ pointers and Rust boxes.

[Verification](../src/surface/verification.rs) checks body safety but
can omit its theorem from the returned list when no explicit postcondition
is selected. [The CLI](../src/bin/click-verify.rs) filters the assumptions
by that list. A missing notice therefore cannot certify that all reached
interfaces were checked. The tests with a false promise still fail when
the helper itself is checked.

The original audit also found an overstated dependence on an external
function. A full local verification of generic identity printed
`extern: ops::helper<u32>` alongside two verified proofs. Moving it to
the interface and asking for `verify ops::helper;` printed
`trusts 1 interface file` alongside both proofs. Repeating the experiment
with a monomorphic `u32` identity produced neither notice. The C++ cell
test listed `Cell<int>::read` as external.

[Dependency tracking](../src/surface/verification.rs) now follows an
instance to its generic declaration when that declaration is in the
import. Each instance keeps its own selected operations. In the Rust
identity example the local and checked runs now report two proofs. The
opaque run reports one proof and one trusted interface. The
[C++ cell](../mdtests/generic_resource_composition_cpp.md) now reports
two proofs and no external method. A library supplying only a concrete
signature remains an assumption. The separate issue with body-safety
obligations above remains open.

## A record can have a place and a value

In [inline-records](charon-trial/inline-records/borrow.click) a `Drain`
has a `slot` field of type `Option<Box<u32>>`. A literal and a read of
`*selected` can denote the same constructor value. Only the place has
an address. Only the appropriate owner can transfer the box. The
[layout binding](../src/languages/interface.rs) maps declared constructor
fields to physical fields by name. [Reading a record](../src/surface/struct_values.rs)
uses that order even when the compiler reorders the fields.

There is still more than one way to ask what a record is.

- [Rust ownership](../src/surface/parser/rust_type_resources.rs) selects
  a shape for a place or an embedded value, then computes payload ownership
  and the default transfer. At the transfer boundary, both an empty
  resource and absence of a move rule can produce `None`. That result
  alone cannot establish that dropping a value is trivial.
- [Drop classification](../src/languages/rust/charon/drop_types.rs)
  records what the compiler must run. The precondition selector then
  asks for a shape again and rebuilds the product projection for a
  consuming method. A missing required method must still be an error.
- The common [resource expander](../src/surface/parser/generic_resources.rs)
  still handles rendered argument names, Rust spelling and C++ template
  context. [Rust type resources](../src/surface/parser/rust_type_resources.rs)
  split some applications back into strings. The typed bindings have yet
  to replace these handoffs.

Keep the distinctions, share their input. Given a resolved declaration,
its binder slots and the selected source arguments, retain one typed
application with links to its logical constructor, field mapping when
addressable, resource policy and selected operations. A use can request
a value, a place or a move. It must never obtain a permission from
equality of values. In C the explicit policy is an input even when
both source types are identical.

## A missing rule at function exit

Consider `fn caller(v: &mut Vec<u32>, token: Token) -> &mut u32 { &mut v[0] }`
where `Token` has one `u32` field. With a nonempty vector, the goal is
`*result == old(v[0])`. Replacing `Token` by `u32` passes. With `Token`,
the proof separates the element from the parameter, then preserves
the read through the return statement. It stops at the subsequent
retirement of private storage.

The following C reduction needs no type variable, collection, destructor
or Rust loan. Save both blocks as `forward.md` and run
`click verify --locked --checked-only forward.md`. The helper hands
back a cell with the old value. Its caller knows no address equation
between the returned pointer and `p`.

```c filename=forward.c
struct token { int i; };
int* loan(int* p) { return p; }
int* relay(int* p, struct token t) { return loan(p); }
```

```click
verifying "forward.c";
int* loan(int* p) {
    consumes *p;
    produces *result;
    ensures *result == old(*p);
} by {
    step();
    have *result == old(*p) by { close(); }
    close();
    close();
}

int* relay(int* p, struct token t) {
    consumes *p;
    produces *result;
    ensures *result == old(*p);
} by {
    let { result: q } = step();
    have separate(memory(*q), memory(t.i)) by { close(); }
    step();
    have *q == at(statement(0).exit, *q) by { close(); }
    close();
    have *result == old(*p) by { close(); }
    close();
}

termination by {
    check_termination_local("loan");
    check_termination_component("loan", normal);
    check_termination_local("relay");
    check_termination_component("relay", normal);
    check_termination_callbacks();
    close();
}
```

The failed step is `*q == at(statement(0).exit, *q)`. The trace shows
one lifetime end, for `t`. The separation just proved covers its entire
storage. Change `struct token t` to `int t` in both signatures and remove
the `have separate` line. Both proofs check with search disabled.
Providing `result == p` in the helper's contract also suffices in the
implicit proof. That stronger promise is unnecessary for a cell the
caller already owns.

The C++ version uses the same source with `noexcept` on both definitions
and `Token` as the record name. Its proof names `call(loan, 0).exit`,
since this import has no source statement selector. Again the scalar
control passes and the record fails at the read equality, with the
separation in scope. With implicit proofs, the same distinction holds
whether `loan` is local, opaque or imported and checked.

The [return producer](../src/kernel/functions.rs) ends automatic
lifetimes after the statement snapshot. [Statement cleanup](../src/kernel/region_footprint.rs)
can already be composed with a statement. The
[preservation rules](../src/kernel/proof/preservation.rs) have limited
support for a subsequent retirement when proving definedness or
viewability. Read equality compares the two endpoints of the supplied
footprint. Permission to read a cell alone gives no equality between
two states. See the [preservation reference](../docs/reference/tactics/index.md#preservation).

**Proposed rule.** Given a checked transition from statement exit to
published function exit that only retires known private objects, a
defined typed read of a live cell has the same value at both endpoints
if its entire range is separate from every retired object and it remains
readable. Have the producer expose the exact transition for the usual
preservation check. Reject an overlap, unknown separation, an intervening
write or a read of the retired object. A destructor that can write memory
must contribute its own call effects before this rule applies.

This is a missing inference over recorded effects. It needs no library
axiom about returning references, and no search through memory history.

## Adding a library type

A source-name entry answers which declaration the compiler selected.
That is different from choosing a permission, a layout or a postcondition.
The [library rules](../docs/concepts/library-interfaces.md) put the
latter in Click interfaces, with compiler evidence for source semantics.

### Extension test

I tried adding `LinkedList<T>` in a disposable checkout. The stock
importer refused `LinkedList<T, Global>`. I used the existing
[indexed owner](../library/rust/effects.interface.click) with a fresh
logical type, `count_items`, `item_at` and `replace_item`. The sequence
index in a specification denotes a logical position. Rust's list has no
index operator.

The experiment added 140 lines of Click declarations, six lines in the
[source name table](../src/languages/rust/names.rs) and five to register
and embed the module in [the library](../src/surface.rs) and
[its index](../src/surface/names.rs). It used the existing importer,
resource expansion, loan lowering and kernel rules. Adding `is_empty`
to the already registered `VecDeque` needed only a method contract.

| Probe | Result in the experimental build |
| --- | --- |
| `is_empty` on both owners, `push_back` on the list | Each proof passed. Reversing the empty result on either type and dropping the insertion bound each failed. |
| [Deque examples](charon-trial/indexed-owners/items.click) adapted to list operations | Generic identity, pushing and popping at both ends, and transferring an element to a vector passed. |
| `LinkedList<Option<Vec<Cleanup<T>>>>` and `Vec<Option<LinkedList<Cleanup<T>>>>` | Both orders passed. Removing the live-element requirement on the list failed at `LinkedList::drop`. |
| [Optional loans](charon-trial/optional-loans/slots.click) adapted to `front` and `front_mut` | Returning either loan, observing a boxed option and taking the payload passed. Expiry describes the new list using `replace_item`. |
| [Inline records](charon-trial/inline-records/borrow.click) adapted to the list | Pushing a `Drain` and returning shared and mutable references to the front record passed. |

Across seven successful inputs, 21 proofs verified. All four negative
controls failed at the intended obligation. The experimental build passed
71 expansion sites, 379 fact round trips and 703 fact-stability checks.
It trusts the new contracts, like the other bundled interfaces. This
establishes reuse of an existing protocol. The list implementation was
outside the proof, and the experiment adds no shipped library support.

### Where names still affect behavior

- Rust [recognizes](../src/languages/rust/charon.rs) a compiler box,
  checks the path and diagnostic identity of an indexed owner and expects
  its element and allocator arguments. The [method adapter](../src/languages/rust/charon/indexed_methods.rs)
  checks inherent signatures with the element first and has specific
  requirements for `Index` and `IndexMut`. This describes a family of
  dense sequences. A map with an independent key type does not fit it.
- The bundled [effect catalog](../src/languages/rust/standard_library/effects.rs)
  recognizes headers one line at a time and registers observers, handles,
  loans and expiry relationships. An ordinary project interface does not
  register these effects. [Borrowed method import](../src/languages/rust/charon/borrowed_methods.rs)
  still enumerates iterator and conversion methods.
- Rust builds [`Option` and `Result` variants](../src/languages/rust/charon/enum_values.rs)
  by name, has a [scalar option fallback](../src/surface/parser/rust_reference_authority.rs)
  and recognizes the [optional box layout](../src/languages/rust/charon/value_layouts.rs).
  The [Rust parser](../src/surface/parser/rust_syntax.rs) recognizes
  `impl Destruct` and `drop_glue`. An ordinary bound predicate at the
  logical level does not make compiler glue an ordinary source function.
- Some names implement a language construct. For example, the kernel
  [checks an `Option` equation](../src/kernel/equality_graph/terms/congruence.rs)
  specifically for [`unpack<T>`](type-values-and-any.md). That path
  requires an actual package projection. It grants no Rust ownership
  or cleanup authority.
- The C++ [accessor table](../src/languages/cpp/standard_library.rs)
  knows private field paths for `std::span` and `std::array`. C allocation
  primitives have a different reason to be built in. They establish and
  end allocation lifetimes in the source memory model.

## What to change first

1. **Make trust reporting reflect the proofs selected.** Count reached
   dependencies even for a function with only a body-safety obligation.
   The C control should report the same trusted interface with and without
   a vacuous postcondition. Checking the helper must remove that trust
   only when the selected proof really discharges it.
2. **Keep the function interface complete.** The Rust follow-ups cover
   [substitution](#what-happens-to-the-callers-type-parameter),
   [operation selection](#what-survives-moving-a-destructor-contract)
   and [loan expiry](#publishing-the-origin). Repeat the caller comparison
   for each new effect. Hiding a definition should change which proof is
   trusted while preserving what the caller must supply and can conclude.
3. **Expose final retirement to preservation.** This is independent of
   the interface work and is the smallest fix for returning a loan past
   a by-value parameter. Start with the C reduction, then C++ and Rust.
   Test a retired target, partial overlap and an intervening write.
   None should be justified by the new rule.
4. **Share the typed application.** Migrate record reads, transfer and
   destructor selection together for one product, then its embedding in a
   sum and a collection. A different field order, a renamed binder and an
   additional wrapper should require no new logic.

A new spelling should need a binding. An operation expressible with
existing effects should need a contract. A new effect needs a reusable
rule with an explicit proof obligation and a rejecting case.

## Evidence and scope

The release build and isolated library experiment used the inline
record work (`1c31525fa0`) with upstream `626e87cebf` integrated.
The library changes were confined to the experimental build.
After integrating `ffdcb4cd5d`, the same 71 files and 17 projects
gave identical verdicts, selected proof counts and expected refusals.
The 11 focused audits also gave the same totals. In disposable
projects, 179 checks of the outcomes and diagnostics described above
matched the baseline, including the known failures.

- `click verify --locked` checked 71 files. The 30 positive files
  verified 116 proofs. The other 41 failed with the expected diagnostic.
  In [mdtests](../mdtests) the selection covered Markdown files matching
  `c_generic_resources_*`, `cpp_generic_*`, `generic_resource_*`,
  `generic_callback_*`, `bound_*`, `generic_option_*`, `local_interface_*`
  and `cpp_class_template_verified_once`, plus `generic_option_resource.click`.
- Another 301 proofs passed in `examples/{ordered-keys,trait-dispatch}`
  and 15 [Rust projects](charon-trial). They were `owned-generics`,
  `owned-variants`, `owned-vectors`, `generic-stack`, `generic-swap`,
  `destructor-effects`, `owned-drop`, `composable-drop`, `indexed-owners`,
  `inline-records`, `returned-elements`, `structural-loans`, `loan-groups`,
  `computed-origins` and `observed-origins`.
- `click audit` found no failures at 401 expansion sites, 2,312 facts
  checked for round trips and 4,348 lowerings and reads checked for
  fact stability. This covered the three composition files, the
  conditional instance, both examples above, `examples/rust-parse-u32`
  and the `inline-records`, `indexed-owners`, `destructor-effects` and
  `returned-elements` projects.
- Separately, all five `counted_containment_*` files from the upstream
  update behaved as expected. A [positive count](../mdtests/counted_containment_positive.md)
  let both proofs project a cell from a bag. The other four refused
  to infer containment for a zero or unknown count.
- A separate locked check of [iterator-loans](charon-trial/iterator-loans/slots.click)
  still stops at `loans::exclusive` on the empty-vector implication.
  This failure was also observed before the inline record change.
  It is outside the passing set and is not evidence for either of the
  interface limitations.
