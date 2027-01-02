# Generics across Click, C, C++ and Rust

The [Rust design](abstract-types.md) explains how a generic function can
move and drop an unknown value. This document compares the four clients
of Click's generic machinery. The [design](#one-contract-many-instances)
starts with a substitution law. The [architecture assessment](#architecture-assessment)
applies it to ownership, destruction and returned loans.
The [cross-language audit](generics-audit.md) tests where that law holds,
including what happens when a caller cannot see a definition.

## Verifier design check

- **Fast part.** Binding a parameter, selecting a contract and forming a
  resource determine the meaning of written code. Resolve a parameter by
  declaration and slot. Look up a resource definition by nominal declaration
  and a bound by its slot in the enclosing declaration. Substitute once per
  affected node of the [shared type graph](kernel-types.md). Keep nested
  resources folded until a proof opens them. A projection selects one field,
  variant or range by index. A call never scans implementations, live
  resources or possible argument types.
- **Slow part.** No new search. Retain the selected declaration, arguments,
  bound and source names for printing. Require an expanded proof to replay
  with explicit calls, matches and resource steps.
- **Fact stability.** Lower the same match and projections regardless of known
  equalities. A fact can justify taking an arm or accessing a payload. It
  cannot select an implementation, layout or resource definition.
- **Tests.** Measure deterministic work at 16, 64 and 256 unrelated binders
  and implementations, then at those depths of shared applications. Expect
  indexed lookup on hits and misses and linear work in new nodes for
  substitution. Opening one container must leave nested containers folded.
  Include failed lookups and expansion replay in each increment.
- **Refusal.** A missing declaration, an unbound parameter, a cycle that
  grows an argument, or an unsupported destructor or loan must identify
  the offending operation. None implies an empty resource, an unconditional
  destructor or a loan with no expiry.

## What a caller can use

Apply [contract-only calls](../docs/internals/architecture.md#contract-only-calls)
before lowering a generic call. Make the code that specializes a contract
take a resolved declaration, actual arguments and the selected operations.
Give it no handle to a function body. The definition checker gets both the
body and the same contract. The caller gets the instantiated contract and
evidence for using it. A proof, a trusted import and a bound on an abstract
parameter are different sources of evidence.

The kernel already separates [`FunctionContractInterface`](../src/kernel/primitives.rs)
from the implementation. Preserve that separation upstream. A source
adapter can need additional information to lower later operations such
as the end of a Rust borrow. Retain it with the public declaration,
without teaching the kernel about Rust methods.

Three examples pin down where to enforce this.

- **At substitution**, in `forward<U>(Option<U>)` used with `U = Box<T>`,
  the outer `T` belongs to the caller. Rust [specialization](../src/surface/parser/rust_generic_functions.rs)
  retains the caller's scoped keys from the selected arguments of a
  function, receiver or method. The signature and [ownership rules](../src/surface/parser/rust_type_resources.rs)
  share the traversal that binds the leaves. The compiler's `Copy`
  bound follows its key even when the interface file declares no `T`.
- **At operation selection**, `discard<Vec<u32>>` needs the consuming
  contract selected for `Vec<u32>`. Resolve the dependency of
  `Destruct::ready` at the use from the declared instances. Checking the
  destructor body is a separate obligation. The same dependency must
  remain available when `discard` moves to an interface.
- **At loan expiry**, a promise about `*result` alone does not say where
  a later write goes. Publish the [returned loan](../src/languages/rust/loans.rs)
  with its receiver, saved inputs, result projection, backing and expiry.
  If the contract promises slot zero and the body returns slot one,
  reject the implementation. If the contract leaves the slot unspecified,
  the caller cannot conclude that a write updates slot zero. Any inferred
  slot on which the caller relies must be part of the exported contract.

The [audit](generics-audit.md#what-the-caller-knows) records the original
failures and their regression tests. For each change, apply the
[same caller tests](../docs/internals/feature-playbook.md#testing-a-call-boundary)
before extending the set of supported types.

## What travels with T?

Consider taking the value from a slot and leaving it empty. The result is
the old option. That equation suffices for a pure calculation. A caller
holding a box also needs to know **who can free the allocation**. A caller
running a comparison needs a contract for that operation. Keep these three
questions separate.

1. **Which value?** Use [generic calls](../docs/reference/language/grammar.md#generic-calls)
   and [type quotation](type-values-and-any.md). Check a body with rigid
   parameters. Preserve concrete theorem instance checks. A theorem about
   `Option<T>` needs neither a size nor a destructor.
2. **What does it own?** Write `T(x)` for the resources transferred with a
   program value. In a generic body this assertion is opaque. At a call,
   substitute the argument's resource definition. Keep authority over the
   storage containing `x` separate. A pure term may appear twice in a proof
   without duplicating any resource.
3. **What may the code do?** A bound supplies named operations with contracts.
   Layout facts come from the source type's guarantees. A pure type can
   instantiate a theorem even when it cannot instantiate a stored field.

The distinction matters when two source types have the same logical
representation. A borrowed pointer and an owning handle can carry the same
address. Key the pure instance by the logical arguments. For program
contracts also retain the resolved source declarations, layout and selected
operation contracts wherever the body depends on them. Never recover
ownership from an address, a `type` value, or equality of packed values.
In C, where even the source type can be identical, express ownership in a
named resource selected explicitly by the contract.

## Substitution through a container

At a program binder, carry a logical type and a rule mapping a value of
that type to a resource assertion. The rule can be empty. Supplying the
rule grants no ownership. This is related to passing a
[resource type to a mutex](../docs/internals/resource-parameters.md),
except that the payload becomes available only when the option is opened.

For a C payload of type `int *`, consider two contracts with the same
logical option. One borrows the pointer and the other transfers a named
`buffer(p)`. The former contributes no payload ownership. The latter
requires the caller to supply `buffer(p)` when inserting `Some(p)`.
They can share a theorem about the tag. They must have distinct resource
instances even for the same pointer. A caller cannot fold the borrowing
instance and open it as the owning one.

Require the following substitution law. Deriving the resource of
`Option<T>` and then substituting the argument for `T` must give the same
assertion as deriving the resource directly at that argument. Apply the
same substitution to preconditions, results, nested fields and drop
contracts. Retain the selected rule in the folded instance so a later
unfold cannot choose again. A missing rule on a required program argument
is an error. Only a known empty rule may erase a clause.

## One contract, many instances

Start with a generic declaration and a use. Resolve the declaration at
the use site. Bind its type parameters to arguments by position, including
when two parameters get the same argument. Resolve every use of a formal
in the declaration's scope. The substitution is simultaneous. At
`Pair<B, A>` a reference to the first formal becomes the caller's `B`
even when the second formal is also spelled `B`. A field named `A`, a
constructor named `A` and a shadowing quantifier are independent names.

Keep the following information until the operation that needs it.

| Input | Identity | Used for |
| --- | --- | --- |
| Logical type | Constructor and argument types, or binder and slot | Type checking pure terms and applying theorems |
| Program type | Resolved source declaration and arguments, including representation facts supplied by the frontend | Storage, calling convention and source-language operations |
| Ownership | Selected resource declaration and arguments, or a derived rule over fields and cases | What crosses a move, an explicit transfer or an expiry |
| Operation | Selected method or callback and its bound evidence | Preconditions, effects, results, destruction and reborrowing |

Use a typed tree for the parts of a contract that vary. A type application
has child types. An expression referring to a parameter has a slot and a
type. Substitute children before printing any source spelling. Preserve
the declaration's source positions for diagnostics. The existing parser
can still receive tokens at its boundary. Neither a rendered type prefix
nor a search for a parameter's name in a string determines a contract.

**Ownership.** Resolve each moved parameter and result after applying
the substitution. Use the same lookup as an explicit `T(x)` clause.
An explicit transfer replaces the corresponding default. This matters
for operations like `take` that exchange a whole owner for a payload and
a new owner. A reference grants access to storage under a separate rule.
An opaque type, a known empty owner and an unknown type are distinct.

**Destruction.** A product owns its initialized fields. A sum owns the
fields of the selected arm. An indexed owner declares an index domain
and a value projection. For an owner `c` of elements `E` its cleanup
precondition includes

```text
forall i. live(c, i) implies ready(E, element(c, i))
```

Bind a fresh index at every level. Substitute the *current* projected
value in both the domain and the next projection. A checked consuming
destructor takes responsibility for its own children. Its caller proves
its precondition once. A transfer out removes the child from future
cleanup of the parent. These rules cover a deque of optional vectors and
a vector of optional deques without a rule for either nesting.

**Destructors are functions.** Give each consuming operation the same
contract as any other call. Its ownership clauses say what transfers,
its preconditions say when it can run, and its memory clauses delimit the
effects. Check the implementation once, including compiler-inserted calls
at assignment and scope exit. Specialize the public contract with actual
types and arguments at the call site. The proof and body stay with the
definition.

Declare a precondition as a predicate member of a bound. Like a
function member it has a typed signature, stays opaque at an abstract
type and selects a definition at a concrete type. The instance can name
a predicate or project a program contract's value requirements with
[`requires(f)`](../mdtests/bound_predicate_requires.md). This works even
when the caller has no access to the body of `f`.

For [`Destruct<Maybe<T>>`](../mdtests/bound_conditional_instance.md), the
instance requires `T: Destruct`. The implementing predicate matches on
the value and calls the member at `T` for a present payload. That call
stays abstract until the caller supplies evidence for `T`. At
`Maybe<Maybe<Flag>>` both layers use the same definition. The instance
checker follows immediate type arguments, merging repeated requirements
at each argument. Each selected implementation and law proof is checked
once under its declared parameter bounds.

When checking definitions for cycles, record which member a generic
helper demands on which parameter. Forward that demand through the
actual arguments at each use. A call at `Flag` depends only on the
selected implementation for `Flag`. An unrelated instance such as
`Maybe<Flag>` can itself call that helper without introducing a cycle.
Calling the helper on the enclosing value again is a genuine cycle.
This analysis checks declarations. A proof of a program call uses the
selected contract. Rust [links the program contracts](../src/surface/parser/rust_interfaces.rs)
of the entry and its imports before selecting instances. A generic
contract keeps its lexical bindings and its declaring interface. The
selected type can come from the caller and its [consuming operation](generics-audit.md#what-survives-moving-a-destructor-contract)
from another import or the library.

In Rust the compiler selects the consuming operation before a nominal
owner and a borrowed pointer can acquire the same logical representation.
The [library](../library/rust/destruct.click) declares the bound
`Destruct<T>` and its predicate `ready(value: T)`. The [effect declaration](../library/rust/effects.interface.click)
binds this member to `requires(Destruct::drop_glue)`. A [pure Click
client](../mdtests/bound_predicate_destruct.md) can import the same
declaration and supply an instance for its own datatype. At an abstract Rust type
the library's `mem::drop<T>` consumes `T(x)` and requires
`Destruct::ready<T>(x)`. The proof needs both.

```click
fn destructor_effects::discard<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
}
```

`pass(x)` can transfer the same owner back without requiring readiness.
`swap` exchanges two initialized places. A conditional consumer can
require readiness of just the value it will discard on each branch.
When a precondition is missing, the drop fails in the implementation.
When a precondition is stronger than necessary, callers still owe it.

At a known type, [specialization](../src/surface/parser/rust_drop_contracts.rs)
selects the consuming function before source type erasure. The
[contract projection](../src/surface/bounds/preconditions.rs) reads the
same parsed value requirements as `requires(f)`. A checked
`Destruct::drop_glue(self)` encapsulates the mutable `Drop::drop` call
and subsequent field cleanup. For a structural type, follow its fields,
the active variant or the library's declared owner contract. Retain
the dependency on each selected operation for termination and assumption
reporting, even if it has no preconditions. A type argument makes its
operations available. Only a call or a contract that selects one needs
its specification. Extra permissions cannot be supplied by a pure
operation. They require an explicit memory contract.

For a Rust record, [select the operation](../src/languages/rust/charon/drop_types.rs)
from the compiler's declarations, before adapting any function body.
The [typed result](../src/languages/rust/schema.rs) distinguishes trivial
cleanup, a consuming value call, a user method alone and compiler glue.
The last two act on the record's place. When both a method and field
cleanup are needed, the glue is the entry point. Its checked body calls
the method and drops the current fields in compiler order. A caller
uses just the entry point's contract.

A record can offer that same checked glue as a consuming operation.
In [the owned-record example](charon-trial/owned-drop/records.click),
`fn drop_glue(self)` takes the field resources of a move. Rust gives the
implementation a place for the moved value. The ordinary contract checker
uses the permissions for that place and the fields to verify the whole
glue, including the method call. The bound predicate projects only the
written value preconditions. A record stored inline in a variant or an
indexed collection uses a single constructor. Bind fields in declaration
order, even if rustc changes their order in memory. An owning pointer
already supplies the record's address, so its guard uses the usual field
reads. In all three representations the same operation supplies the guard.
The address of a moved record does not travel with its value. A contract
needing it or additional permissions stays explicit as `fn drop_glue(&mut self)`.

This choice follows inline fields and the parameter slots they actually
store. In `enum Bucket<K, V> { Missing(K), Items(Vec<V>) }`, a box in
`K` is inline and a box in `V` belongs to the vector. The
[same enum](charon-trial/record-drop/records.rs) selects compiler glue
in `Inline` and a consuming value call in `Archive`. A consuming
operation accounts for its contents. In `Queue<T>`, the head uses
`Cleanup<T>`'s consuming contract directly. The tail reaches the same
contract through a vector of options. The importer indexes uses by
declaration and slot, then propagates requirements through reverse field
edges. A slot becomes visible once and each edge carries a bounded number
of changes. Repeated and recursive uses need no recursive type expansion.

**Use one constructor for a record wherever its value occurs.** A record
place has a [layout](../src/languages/interface.rs) indexed by field name.
The imported product identifies the datatype at its type arguments and
the field names in declaration order. To [read a place as a value](../src/surface/struct_values.rs),
apply that constructor to the fields read at their actual offsets. Literals,
by-value arguments, dereferenced loans and values embedded in other types
then agree even if the compiler reordered fields. Records used only as
places can keep private snapshot datatypes. Neither representation carries
permission to access the original storage.

[Moving and borrowing records](charon-trial/inline-records/borrow.click)
uses ordinary call contracts throughout. A move into a call transfers
field resources once at the declared argument position. Reading through
a returned reference uses the same layout, including for a proof binding
introduced by stepping through a call. The loan's expiry contract returns
the current product and its remaining resources. In `take_at`, the old
field owner goes to the result. In `retag<T>`, the untouched payload
goes back to the indexed owner. Neither case needs a rule about a
particular collection, field or destructor.

Returning a reference while a by-value parameter goes out of scope
also requires a proof that retiring its storage preserves the borrowed
cell. The [function exit example](generics-audit.md#a-missing-rule-at-function-exit)
isolates that obligation in C, C++ and Rust.

**Loans.** The opening contract specifies the permission handed out.
The interface states how to find its backing, what to save at entry,
whether the result is needed at expiry and which companion restores the
owner. A forwarding method may preserve an existing loan. A total
read-only observation of a receiver needs an explicit declaration and a
matching contract. A method name or a shared input and integer output
alone cannot justify taking a snapshot. Source analysis determines *when*
a loan can expire. Click checks the associated resource transfer.

**Where the languages differ.** Pure Click needs only the logical
substitution unless a proof explicitly names a resource. C and C++ can
select two different resources for the same representation. A C callback
uses the selected contract at each indirect call. C++ also supplies
overload selection, lifetime boundaries and obligations on moved-from
objects. Rust supplies the selected generic instance, moves, active drop
paths and borrow frontiers. The source adapter resolves declarations
and emits these events. The contract says what each event transfers.
Do not give another language Rust's implicit move or lifetime rules.

**Acceptance test.** Add a second indexed owner with different source
names, operations and a different logical model. Only the library and
the mapping from source names to declarations should know which owner
it is. Check a move through an unbounded generic function, a returned
mutable loan and a nested destructor. Reject a bad index, an attempt
to keep the owner while it is lent, an unsatisfied cleanup condition
and using one owner's resource as the other's. A passing test obtained
by treating both source types as the same sequence would be unsound.

## One move, four clients

Use the [existing option](../library/option.click) for the logical value.
The following are proposed resource equations. The product combines
disjoint permissions. Empty contributes no permissions.

```text
Own(Option<T>, None)       = empty
Own(Option<T>, Some(x))    = Own(T, x)
Own(Result<T,E>, Ok(x))    = Own(T, x)
Own(Result<T,E>, Err(e))   = Own(E, e)
Own(Pair<A,B>, (a,b))      = Own(A, a) × Own(B, b)
```

Derive the equations from the active variant or initialized fields once per
declaration. A library can instead declare the resource explicitly, as
[Box does](../library/rust/core.interface.click). Use one definition per
owner. Reject conflicting definitions. Keep recursive references folded.

| Client | How to express taking the slot | What must be checked |
| --- | --- | --- |
| Pure Click | The [two-take proof](../mdtests/generic_option_take_twice.md) relates the old, returned and new options. | Apply the generic theorem at `Option<T>` to distinguish `Some(None)` from `None`. |
| C | A sidecar relates a tag and payload to the logical option. A resource describes the owned handle. | Read the payload only on the full branch. Clearing the tag transfers the handle under the contract. Copying pointer bits grants no right to free. |
| C++ | A listed class template implements the slot. | Verify once when every instance uses the same operations under the declared contracts. Account for construction, move and destruction of the source. Refuse an instance that selects an uncovered overload. |
| Rust | Call the existing `Option::take<T>` interface through a mutable reference. | Restore an empty slot and transfer the active payload to the result. Drop only the live variant. |

C gains reusable specifications without changing how C functions are
compiled or claiming a proof for every macro expansion. Check each selected
C body. For C++, a moved-from object can still require destruction. Its
move contract must say what remains. Rust's rule for a moved place would
be unsound there.

Existing examples exercise the pieces separately in
[pure Click](../mdtests/algebraic_generic_theorems.md),
[C](../mdtests/algebraic_generic_theorem_in_c_proof.md),
[C++](../mdtests/cpp_generic_resource_checked_once.md) and
[Rust](charon-trial/owned-generics/owned.click).

## The test that distinguishes ownership from equality

Start with a slot holding `Some(b)` for `b: Box<T>`. The slot owns the box
allocation, the initialized cell and `T(*b)`. After one take the result
owns all three. The slot still has its storage and holds `None`. A second
take returns `None` and transfers nothing. Dropping the slot and then
unboxing the first result must return the original value with its resource.
Refuse freeing through the slot, returning the payload twice, or dropping
the first result and keeping its payload. Repeat at `T = Box<u32>`, a
zero-sized type and a user-defined owner. Repeat with a differently named
two-variant enum to catch name-based handling.

The [vector fixture](charon-trial/owned-vectors/vecs.click) exercises
`Vec<Option<Box<T>>>`. The [logical sequence](../library/rust/vec.click)
describes the initialized prefix. An [opaque owner](../library/rust/core.interface.click)
covers the buffer and the resources of exactly those elements. Push
transfers one option into the prefix. Pop shortens the prefix and returns
that option inside `Some`. A pushed `None` and an empty vector give
different results. Dropping the remaining vector preserves a box already
popped from it. These operations keep the buffer private and count live
elements even when their byte ranges are empty.

The [element borrowing fixture](charon-trial/borrowed-vectors/slots.click)
uses the [index interfaces](../library/rust/index.interface.click).
A shared loan projects a read-only view of the indexed cell and its
payload from the vector's opaque owner. An exclusive loan splits off
one initialized cell and its type resource. A token retains the rest of
the vector and the original index. Ending the loan joins the slot's
final contents to that token. Both operations are independent of the
length of the initialized prefix. A subsequent push can reallocate
only after the vector owner is available again.

The [owned range tests](abstract-types.md#borrowing-an-owned-range) cover
borrowing and storage identity independently of element ownership.

## Bounds and traits

[Typeclasses](typeclasses.md) separate laws that a pure model must
satisfy from the contract that connects a program call to the model. See
[ordered keys](../examples/ordered-keys/README.md) for one shared proof
used by C, C++ and Rust clients.

Generalize the [Rust trait contract rule](../docs/reference/rust.md#trait-method-interfaces).
Check the generic body against the bound's interface. At a call, forward
an enclosing bound or supply the implementation selected by the source
language. An implementation must accept every permitted input and establish
the promised result, resource transfer and effects. Record imported
assumptions under the [library rules](../docs/concepts/library-interfaces.md).
Reject a missing or ambiguous selection at the call.

For example, a generic search can use a comparison callback in C, a
selected comparator in C++, a Rust trait method or a pure Click predicate.
Each can support a theorem that the returned index satisfies the predicate
if the implementation contract relates its result to that predicate and
preserves the observed data. Proving that binary search finds every present
key additionally needs ordering laws and a sorted input. Method names
alone imply no laws. Only pure operations may appear directly in pure terms.

[Resource bounds](../docs/reference/language/grammar.md#resource-bounds)
retain each use and its enclosing binder until the visible instance
catalog is available. A resource
can require `Copy` or the weaker `TrivialDrop`. The latter requires no
automatic destruction of the value. Neither requirement changes what
the resource owns. An unbounded body must still work for an owner that
requires cleanup. The [key example](../mdtests/bound_copy_evidence.md)
forwards `Copy` through a user bound. Its `TrivialDrop` implication
holds equally for a logical predicate and for a resource application.
Compiler evidence belongs to the source parameter that introduced it.

The [price example](../mdtests/generic_resource_traits.md) uses a
user-defined bound on a resource. The parser retains the typed application
and its enclosing resource binder until module linking has supplied the
visible instances. The ordinary bound checker selects a pure operation by
logical type or forwards a declared parent. The instance must establish
the declared laws. An imported source method still needs a program contract
to relate its behavior and effects to that operation.

Keep Rust's supported `Copy` rule local to its binder. An empty resource
alone grants no permission to run a source-language copy. A `Clone` bound
permits a call with its own effects and result resource. It cannot justify
duplicating the input resource. Start with statically selected operations.
The [exchange example](../examples/trait-dispatch/README.md) separates
the logical instance from runtime selection. A C callback carries a
specialization of a named contract. A C++ virtual call or a Rust trait
object uses the receiver interface. Each contract connects the old state,
the result and the new state to the same pure operation. A caller with
an abstract receiver can rely only on its interface. Associated types
still need their own selection rules.

## Checked cases and limits

1. [Owned generics](charon-trial/owned-generics/owned.click) puts
   `duplicate<T: Copy>` beside `discard<T>`. The import distinguishes
   parameters with different ownership before specializing calls. Each
   `Copy` binder gets its key independently of the other declarations
   present in the capture. The
   [Rust sidecar pass](../src/surface/parser/rust_type_resources.rs)
   resolves bounds by the function path or the receiver, trait and
   method of an impl. It binds them before elaborating trait contracts,
   including in method proofs. A second use of a moved unbounded value
   still fails.
2. [Standalone Click](../mdtests/generic_option_resource.click) now selects
   generic resources by explicit Click type arguments. Its option model
   distinguishes an empty slot from one holding an empty option. The
   [shared resource expansion](../src/surface/parser/generic_resources.rs)
   carries the payload permission through the selected instance. The
   [C sidecar](../mdtests/c_generic_resources_optional_pointer.md) uses one
   `buffer<T>` for borrowed and owned pointers. Null denotes an empty slot,
   so this representation cannot distinguish a stored null from absence.
   The [C++ sidecar](../mdtests/cpp_generic_slot_optional_pointer.md)
   checks the same policy in two class templates. Moving a cell with
   `take` and `insert` clears the source before both destructors run.
   A borrowing slot can go out of scope while the caller still owns the
   cell. A [callback with the wrong write effect](../mdtests/generic_callback_wrong_effect.md)
   fails even when its result satisfies the logical model.
3. [Owned options](charon-trial/owned-options/slot.click) now use program
   enums, variant-derived resources and drop, and the ordinary
   [`Option::take<T>` contract](../library/rust/core.interface.click).
   The same fixture checks that `unwrap` returns the original payload,
   `unwrap_or` takes both arguments and explicit drop behaves like scope
   exit. [Owning variants](charon-trial/owned-variants/slot.click) check
   `Result<Box<T>, Box<E>>`, a crate's `Either<A, B>` and a three-way
   enum with an empty arm and a two-owner arm. The declaration indexes
   each arm's clauses by constructor. A folded enum can move before
   the constructor is known. Opening it only exposes the chosen arm,
   and closing it spends those resources once.
   [Nested fields](charon-trial/enum-composition/slot.click) compose a crate
   enum, a vector, library enums, boxes and a record at their declared types.
   The [generic stack](charon-trial/generic-stack/stack.click) stores the
   enum beside a length. Each node holds the element's type resource.
   Popping transfers it to the result. Dropping a nonempty stack
   requires readiness of the elements that remain.
   [Stored enum proofs](charon-trial/enum-layouts/slot.click)
   check distinct compiler sizes and alignments and preserve neighboring fields.
   [Enum destructors](charon-trial/enum-drop/slot.click) verify a generic
   `Drop` method once and apply its contract before selecting the fields
   to drop, including at a concrete instance.
   [Record destructors](charon-trial/record-drop/records.click) check
   a method followed by a vector inside a crate enum, and a method
   that clears an option before the compiler drops its contents.
   [Consuming destructors](charon-trial/composable-drop/slot.click)
   package both steps for a projected payload. Each initialized vector
   position requires the preconditions of the consuming methods reached
   through its active variants and nested collections. For
   `Vec<Option<Vec<Cleanup<T>>>>` this checks every live element of
   each present row against that row's own length. Popping or removing
   a row transfers its cleanup obligation to the result.
   [Generic calls](charon-trial/destructor-effects/values.click) move and
   exchange a `Vec<Option<Cleanup<T>>>` containing arbitrary entries.
   Dropping it requires each live `Some` payload to be ready. In
   `keep_first(b, a)`, only `a` needs that proof, even though both
   arguments have the same type.
4. [Swap](charon-trial/generic-swap/swap.click) moves an opaque `T`
   between initialized cells. [Pop and remove](charon-trial/vector-removal/slots.click)
   return the selected value with its owner. [Iteration](charon-trial/iterator-loans/slots.click)
   and [nested splits](charon-trial/deep-splits/ranges.click) lend
   elements while the owner of the backing storage is suspended.
   [Computed origins](charon-trial/computed-origins/ranges.click) carry
   arithmetic on entry values through helpers, including into the update
   that restores the owner.

5. [Indexed owners](charon-trial/indexed-owners/items.click) pass a
   `VecDeque<Option<Box<T>>>` through an unbounded `T`, move elements
   at each end, transfer a `T` between collections, return shared and
   mutable elements and clean up a deque of vectors and a vector of
   deques. Their logical projections have different names. Each nested
   level uses its own declaration.

## Architecture assessment

**Keep the split between values, resources and method contracts.** The
[Click](../mdtests/generic_resource_composition.md),
[C](../mdtests/generic_resource_composition_c.md) and
[C++](../mdtests/generic_resource_composition_cpp.md) examples specialize a
resource inside another resource. Opening the outer one supplies exactly
the selected inner permission. The [dispatch example](../examples/trait-dispatch/README.md)
shows why a separate method contract matters. The pure model selects
the value to write. A C function pointer, a C++ virtual method and a
Rust trait object each need evidence for the write and for the state
left afterwards. The shared proof rules can express this distinction.
Source adapters still have to account for C's explicit ownership policy,
C++ destruction after a move and Rust's borrow frontiers.

**Resolve a returned loan once.** Consider
[`after_mut(skip, v, start)`](charon-trial/computed-origins/ranges.rs).
Following the call to `next_mut(v, start + skip)` gives one receiver
and one index, `(start + skip) + 1`. The [origin analysis](../src/languages/rust/lowering/returned_loans/inputs.rs)
substitutes parameters simultaneously. The [contract](../src/surface/parser/rust_generic_functions.rs)
and the [expiry call](../src/languages/rust/lowering/moves/loans.rs)
use that same expression. The definition proves Rust's panic checks,
and expiry uses the operands saved at the call. This works independently
of whether the element is a word or an `Option<Box<T>>`.

The [effect declarations](../library/rust/effects.interface.click)
state how a library call passes its receiver, optional parent pointer,
result and entry snapshot to its expiry companion. The
[library mapping](../src/languages/rust/standard_library.rs) binds those
declarations to resolved methods. The [Click interfaces](../library/rust/borrowed.interface.click)
specify what that companion restores. [ReturnedLoan](../src/languages/rust/loans.rs)
binds these operations to a receiver, argument expressions and a
`LoanProjection`. The projection follows a path through the result or
recovers all the components of one product.

**Publish the permissions that end the borrow.** For a mutable
index the contract consumes the vector owner, returns the cell and its
contents, and states
`produces element_loan<Vec<T>, T>(v, (start + skip) + 1usize, result, old(*v));`.
The [expiry index](../src/surface/parser/rust_generic_functions/declarations/catalog.rs)
matches the receiver and returned permissions to the resources consumed by
a library `on_expiry` contract. Shared indexing returns an `element_view`
tied to a named input view. Releasing that view needs no saved index, so
two getters with different read indices can publish the same permissions.

[Import](../src/languages/rust/standard_library/openings.rs) instantiates
the library signatures even when the compiler saw no library call.
[Resolution](../src/languages/rust/lowering/returned_loans/declarations.rs)
checks the access mode, saved inputs and result projection. Only that
typed description and the ordinary contract travel to a caller.

A local definition can infer the permissions. An interface must supply
them. Checking a definition relates each escaping borrow to the declared
permissions and proves the resources and value promises. MIR blocks that
open the loan and retire unused siblings stay in the definition. In
particular, a wrapper's body cannot silently add an intact ownership
transfer to the public contract.

**Separate where a reference lives from where it came from.** In
[`find_mut`](charon-trial/structural-loans/slots.rs), the origin is still
`v.get_mut(i)` after two changes of result type. The path selects field
1 of `MaybeRef::Found`. Both the default resource and the expiry take the
same argument the opening protocol expects. Here it is `Some(p)` for
`Found(n, p)` and `None` for `Missing`. Neither needs the intermediate
`Result`. For a nested path, a miss at any level skips the remaining
fields. A whole result needs no reconstruction. A field that already
holds the entire opening result passes that value through. In
`Ok(v.get(i))` only the outer tag needs a match.

At expiry the [program expression](../src/kernel/spec/enum_projection.rs)
evaluates the saved result once and builds the same exhaustive logical
match as the contract. An unknown tag stays symbolic. There is no
extra program branch, load or permission. An ordinary proof can name
the same match, including in `contains` facts about its resource.

The [field index](../src/languages/rust/lowering/returned_loans/shapes.rs)
uses the imported variant declarations while a reference and a box
are still distinct. The [definition check](../src/languages/rust/lowering/returned_loans/repack.rs)
follows the tested discriminant and the returned field to the same
opening. Its [proof](charon-trial/structural-loans/slots.click) still
owes the original resource and backing, including on a miss. A tag
carrying ordinary data, such as `Err(i)`, needs no reference permission.

A [choice of borrowed variants](charon-trial/loan-groups/slots.rs)
can put the reference at a different field in each arm. For example,
`Slot::Plain(p)` and `Slot::Indexed(i, p)` both pass `Some(p)` to the
same expiry. [The proof](charon-trial/loan-groups/slots.click) checks
the label `i` separately. Only one constructor is active. Its selected
payload must be the original reference, and every miss must be empty.
The projection of a nested enum is a tree of exhaustive matches. A
shared layout describes the variants. Each arm can finish the projection
or enter one more match. The importer bounds the expanded tree before
a small set of declarations can produce an exponential number of arms.

The tag and the origin answer different questions. In `pick_mut`,
the wrapper returns either `Ok(v.get_mut(i))` or `Err(v.get_mut(j))`.
The projected value is the inner option. An ordinary conditional term
over the entry flag supplies the index in the resource clause. The
caller can return the loan even with both tags unknown.

When the same operation on the same receiver opens both alternatives,
the [default contract](../src/surface/parser/rust_generic_functions/returned.rs)
can supply that conditional argument. In `either_mut`, both variants
of `Result<&mut T, &mut T>` carry a reference. Only the selected index
must be in bounds. The proof rules out a miss on each path. A choice
between distinct exclusive owners still needs explicit resources for
the selected and unselected owners.

`LoanResult` describes which origins are live together. The shape
determines the contract defaults, shared captures and their last uses.

| Result | Contract | Expiry |
| --- | --- | --- |
| Whole loan, including [siblings from one split](charon-trial/split-loans/halves.click) | One method's resource clauses | One call, with the whole result when the method needs it |
| [Independent openings](charon-trial/computed-origins/ranges.click) | Each loan has its own result field. Shared loans of the same receiver can use the same input view. | Each opening expires once against its own receiver |
| [Fields from one opening](charon-trial/loan-groups/slots.click) | Compose the parent outputs with the permissions requested by its children. | End the children, then restore the original product in its declaration order. |
| [Choice of two loans](charon-trial/conditional-loans/pick.click) | One compatible contract with conditional arguments, or explicit conditional ownership | The saved boolean selects one call |

**Group by opening before checking the receivers.** Two shared
indexing calls can read the same vector, even the same index. The
definition proves two holds on one input view. In `tagged_pair` each
hold follows its own variant tree. The same substitution
cannot give two independent calls exclusive access. For example,
forwarding a result from a two-parameter wrapper checks the receivers
again after substituting the arguments.

For two mutable elements of one vector, `across_mut` opens one split.
A [product](../src/languages/rust/lowering/returned_loans/products.rs)
records where each component went. A field can return a handle itself or
a loan of an element of that handle. The
[contract composer](../src/surface/parser/rust_generic_functions/returned.rs)
pairs each consumed permission with a single matching parent output.
It keeps every unsatisfied obligation at the wrapper boundary or rejects
an incompatible composition. Returning the handles in reverse order or
inserting a scalar between them changes only the result positions.
In `mix_mut`, one field carries the right element and the other the
left handle. They use the same product description as two elements.

The [library](../library/rust/borrowed.interface.click) names each
range by the entry sequence, midpoint and side. Its read-only
`snapshot` supplies these same logical descriptors when a child loan
hides its parent handle. The caller still needs
the two permissions, each tied to its own range. A stated equality
can nominate an exact resource by its argument even in a context with
several siblings. The kernel checks the selected occurrence against
the original request, including the quantity, full arguments and any
required backing. Expiry returns the slots to their halves using the
current sequence each time. Only the original split returns the vector.

A field can itself contain an enum. In `(usize, Entry<'_, T>)`, the
path starts at field 1. Inside `Entry::Present { label, at }`, only
`at` carries the reference. An ordinary `match result.1` sees the
imported field type, including the concrete pointee when `T` is
`Option<Box<U>>`. Skipping the label never changes the field number.

An unspecified tuple or enum result gets one symbolic identity at
the call. Selecting a field of a tuple is a one-arm match. The field
declaration supplies its pointee type. Two selected pointers may alias,
and any permission to dereference them must follow from the contract.

For several variants the tag can stay unknown. An exhaustive
[`match`](../src/kernel/primitives/kernel_term/matches.rs) returning
a pointer has the same scoping and constructor rule as one returning
a number. Knowing the constructor identifies the entire pointer,
including its origin, bounds and slice length. Evaluating the expression
does not split a path or choose an address using facts.

The [projection](../src/surface/projections.rs) is also a place when
each arm selects a field of its own pattern, possibly through another
exhaustive match. For example, given `Result<&mut T, &mut T>`, the
opening contract can provide the cell at
`match result { Result::Ok(p) => p, Result::Err(q) => q }`. The
caller returns that cell at expiry, even when it never inspects the
tag. Both uses resolve the field types from the instantiated datatype.
A bare reference has to come from every variant. An opening that
returns an optional reference can instead recover a missing case using
the constructor in the opening's contract.

The [call record](../src/surface/tuples/call_fields.rs) keeps the
projection that introduced each symbolic component. For example, the
pointer from a call returning `(usize, &mut T)` can be named with
`match statement(0).call(f, 0).result { (_0, _1) => _1 }` even before
destructuring binds the Rust local. The pattern retains the arity.
Each branch keeps its own call occurrences.

In `mixed(a, b, n)`, the first field uses `n` and the second uses `n + 1`.
The caller saves `n` once. The second expiry is its last use. For a
choice, each arm has its own last use. A nested mutable slice takes
its backing pointer from the selected parent field. Each child passes
the saved pointer along one edge, so a deep split never needs to walk
back up the chain at expiry.

The source type matters for proof replay too. In
[`exchange`](charon-trial/iterator-loans/slots.click), the second iterator
item points to an `Option<Box<T>>`. The [printer](../src/surface/diagnostics/rust_spelling.rs)
uses the imported type name to write `Option<*mut Option<Box<T>>>::Some(y)`.
The pointer identifies the payload. The iterator contract supplies permission
to write it. The same example's loops return a Boolean, so a zero test on
the returned byte must come back as a Boolean claim about `result`.

**Bind before specializing.** The [contract type tree](../src/surface/parser/contract_types.rs)
represents applications, tuples and functions over resolved leaves.
[Composition](../src/surface/parser/generic_resources/composition.rs)
binds the enclosing slots once. Each use substitutes its arguments
simultaneously and shares closed subtrees. A dependency cycle that keeps
adding constructors is rejected before enumeration. [Contract bindings](../src/surface/parser/contract_bindings.rs)
separate type and value slots. The Rust and C++ importers supply their
respective argument types, value names and source-specific syntax. The
ordinary parser still reads the specialized signature and clauses.
The typed representation covers the varying parts of a contract.
Proofs keep their existing AST.

The ordinary type parser resolves nested Click models in pure, C and
C++ code. Clang's integer ranks are part of C++ program identity.
`ticket<Option<int32>>` and `ticket<Option<int>>` select the same
resource, while the [unsigned application](../mdtests/generic_resource_composition_cpp_wrong_payload.md)
selects a different one. An [unbound payload](../mdtests/generic_resource_composition_cpp_unbound.md)
is an error. A C++ template binds its type parameters in its signature,
contract and proof. A class member selection like `p->T` preserves its
field name even inside a template with a type parameter `T`.
Rust uses the compiler's nominal type paths
and the [interface header types](../src/languages/rust/standard_library/effects/signature.rs)
to bind the same slots even when an expiry companion renames them.

**Keep the two meanings of arithmetic distinct.** A returned loan's
arithmetic reaches the expression parser as a [typed input](../src/surface/parser/rust_generic_functions.rs).
In `stride_mut`, Rust requires a nonzero divisor for `%`. In a
[resource argument](../mdtests/quotients_in_resource_arguments.md) the
same operation is total at zero. A signed quotient can still require
an overflow exclusion. The resource evaluator checks that premise in
the incoming context.

**Use a nominal owner at every level.** [Move defaults](../src/surface/parser/rust_reference_authority.rs)
consult the [same ownership lookup](../src/surface/parser/rust_type_resources.rs)
as an explicit transfer. A concrete layout can expose the cells of a
declared resource when the function needs direct record access.
[Cleanup](../src/surface/parser/rust_drop_contracts.rs) instantiates
`Destruct::ready` in ordinary function contracts and retains edges to
the methods responsible for each child.
The [selected predicates](../src/surface/parser/program_predicates/selections.rs)
are constructed in dependency order from the parsed contracts. Callers
check the typed receiver before applying the usual capture-avoiding
substitution. The argument can disappear entirely when a guard is
unconditional, so it gets the same lexical checks as an unevaluated
operand of `type_of`.
A deque containing a vector uses `deque::item` to select a row and
`vec::get` for its elements. Reversing the nesting reverses these
observations automatically.

**Observe a parameter at entry.** In
[`tail_mut`](charon-trial/observed-origins/ranges.rs) the callee computes
`v.len() / 2` and returns the second half. A loan input can name a
read-only observer and the parameter it observes. A forwarding wrapper
remaps the parameter just as it remaps the loan's backing. The
[`Vec::len` interface](../library/rust/core.interface.click) relates the
result to `click::rust::vec::len(old(*v))`. The callee executes the
source call and proves the resulting resource at that entry expression.

The caller uses the same interface to save one scalar per observer and
parameter at the call boundary. Expiry uses the saved scalar. The
[`take_saved` proof](charon-trial/observed-origins/ranges.click) makes the
timing observable. The callee grows the vector that supplied the index
before returning a different vector's slot through a forwarding helper.

The [deque](../library/rust/deque.click) uses a second observer with
the same protocol. Its size is symbolic. A computed resource argument
that observes `old(*q)` needs permission over the entire typed object
at the recorded point. Equal bytes at a later point cannot supply that
permission. The trusted library currently registers both observers. A
shared receiver and a `usize` result alone cannot promise a total,
read-only projection of the entry value. Extending registration to
user code would require checking that promise.

**Limits.** The indexed protocol covers dense zero-based sequences.
It supplies neither a sparse key domain nor an argument that a buffer
is contiguous. Only the vector has the slice and iterator interfaces.
A checked consuming destructor can expose the supported value guards
over its receiver. Arbitrary caller memory in those guards would need
a specified permission transfer. Neither C nor C++ implicitly adopts
Rust's move, cleanup or borrowing conventions.
