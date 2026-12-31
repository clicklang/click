# Typeclasses in Click

**Implemented.** A Click bound declares functions, predicates and laws.
Each instance supplies definitions and names a proof of every law.
Program contracts relate actual calls to those operations. The
[ordered keys example](../examples/ordered-keys/README.md) shares one
proof across a Rust trait, a C callback and two C++ interfaces. See the
[supported cases and limits](#implementation-and-acceptance).

## Verifier design check

- **Part and reason** — Fast elaboration selects operations before a term
  has a meaning. Fast proof construction applies a named law and checks
  ordinary premises. Program calls still use the execution rules.
- **Fast** — Look up a bound by declaration and binder slot, a member by
  bound and member slot, and an instance by bound and interned logical
  type. Read a program operation by its resolved declaration and static
  arguments, or a callback contract by the selected symbolic pointer and
  contract application. Visit only written inputs and constructed results.
  Never scan implementations, laws, possible callees or facts at a use.
- **Scaling** — The [bound scaling tests](../src/scaling_tests/surface/bounds.rs)
  count deterministic work for hits, misses, conflicts and member lookup
  at 16, 64 and 256. They vary the written applications independently of
  unrelated instances. Charge construction to declarations and new nodes.
  Require indexed access per use, including on failure.
- **Slow** — No instance search. Existing smart tactics retain their
  [2,000,000-unit budget](../src/instrumentation.rs) and exhaustion diagnostic.
  Expansion writes qualified calls, type arguments, `apply`, `reveal`,
  explicit premises and selected call steps. Require replay without search.
- **Fact stability** — No proposition selects a type, implementation,
  arithmetic domain or overload. A fact may discharge a requirement,
  justify a call or refuse it. Retain the same lowered operation on both
  sides of a proof split.
- **Failure** — Name the unsatisfied bound and type, the two conflicting
  declarations, the dependency cycle, the unproved law or the precise
  contract obligation at the selected call.

## What should travel with a type?

Consider two records with key 7 and payloads 10 and 20. A comparison by
key can report equality. Substituting one entire record for the other
would prove that 10 equals 20. A successful search finds a record
**with the requested key**. To prove it found the exact record, the
caller needs more, for example an injective projection.

Three separate questions arise at a call.

1. **What does the comparison mean?** A pure order on keys supplies the
   mathematics. A typeclass packages its operations with the required laws.
2. **Which operation runs?** Rust or Clang selects a declaration, or the
   program supplies a callable value. The call's contract relates its result
   to the comparison on the keys of the arguments.
3. **Why can we call it here?** The caller supplies preconditions, valid
   borrows and resources. The implementation must meet the contract,
   including its effects on the keys and any comparator state.

Share the first answer wherever the mathematical model agrees. Check the
last two for each program interface. This develops the
[generics design](generics.md#bounds-and-traits) and keeps its separation
of values, ownership and operations.

Click already checks [generic theorems](../docs/reference/language/grammar.md#generic-calls)
at arbitrary types and lets a theorem take [functions with stated
premises](../docs/reference/language/grammar.md#function-parameters-in-pure-theorems).
An explicit function argument is a good fit when a caller chooses a policy.
A bound earns its place when many clients need the same operations and
proofs at an arbitrary type. Click and the source compiler control
`Packable`, `uintn`, `intn`, `Copy` and `TrivialDrop`. Other bounds,
including `IntRange`, admit user instances.

## Declaring a bound

Start with one logical type parameter per bound. A function member is a
total specification function of its inputs, independent of memory.
A predicate member denotes a proposition at the caller's observation
point. Its implementation can be a named predicate or the propositional
preconditions of a program operation. Neither kind of member can transfer
resources. A program call needs the permissions in its own contract.
Predicates used by laws must be independent of memory in each instance.

A law has a theorem's typed parameters, requirements and conclusions.
The implementer proves it. A client can cite it under the bound. A
declaration alone adds no global axiom.

```text
bound IntRange<T> {
    function lo() -> Integer;
    function hi() -> Integer;
    function value(x: T) -> Integer;
    function clamp(n: Integer) -> T;

    law limits() {
        ensures lo() <= hi();
    }
    law read(n: Integer) {
        ensures value(clamp(n)) == int_range::clip(n, lo(), hi());
    }
    law rebuild(x: T) {
        ensures clamp(value(x)) == x;
    }
}
```

Here `int_range::clip(n, l, h)` is an ordinary Click function returning `l` below the
interval, `h` above it and `n` inside. The total `clamp` lets a client
define checked, saturating and exact conversions without a new rule for
partial functions. Use short member names inside a bound. Outside it,
write `IntRange::value(x)`, `IntRange::lo<T>()` or
`apply(IntRange::read<T>(n))`. Ordinary generic inference applies. Even
a nullary member retains T.

These laws say that the values of T correspond exactly to a nonempty
interval of mathematical integers. For `n = value(x)`, `read` and
`rebuild` give `n == clip(n, lo(), hi())`, hence the range of every
observation. Every integer in range has a representation by `read`.
If two observations agree, applying `clamp` and then `rebuild` gives
equality of the original values. This last law rules out the record
above if `value` forgets its payload.

### An implementation

Take `Direction` with constructors `Backward`, `Still` and `Forward`.
Define `displacement` by cases as −1, 0 and 1. Define `select_direction`
by the sign of its argument. The nullary functions `least` and `greatest`
return −1 and 1. An instance names existing definitions and theorems.

```text
instance IntRange<Direction> {
    function lo = least;
    function hi = greatest;
    function value = displacement;
    function clamp = select_direction;

    law limits = direction_limits;
    law read = direction_clamp;
    law rebuild = direction_rebuild;
}
```

The three proofs establish `least() <= greatest()`, the result of reading
back any integer after selection, and reconstruction of each constructor.
For example, the second proof splits on negative, zero and positive
inputs. On the positive branch an integer is at least 1, so both sides
are 1. The proof for a client of the bound never learns the constructors.

Require one definition per operation and one proof per law. Check the
resolved signatures and the usual termination rules. Substitute the
actual operations into the law statements. For example, the obligation
for `rebuild` is `select_direction(displacement(x)) == x` for arbitrary
`x: Direction`. The named proof must establish that statement up to
ordinary binding and substitution. Use a wrapper theorem to derive it
from a stronger result. Extra premises require proofs of their own.

Check the named proofs in theorem declaration order. Use the instance's
laws only after the last witness. This rule also applies to an explicit
application of a generic theorem with that bound on the concrete type.
A proof can use the concrete functions and already established lemmas.
Reject cycles, including one through a generic theorem that needs the
instance under construction. A contradictory bound can have no verified
implementation. A theorem requiring it remains conditional. Keep the
provenance of any [imported assumptions](../docs/concepts/library-interfaces.md)
visible to clients. Declaring an instance gives no new way to assume a law.

### Generic proofs and identity

Check the body once, even if unused. A binder `T: IntRange` introduces a
fixed arbitrary T plus access to the declared operations and laws. Keep
the operations on T opaque. `apply` specializes one law at the written
inputs and checks its premises, just as for a theorem. It adds only the
selected conclusions. At a concrete type `reveal` can use the ordinary
defining equation.

For example, prove the range lemma above once. Given a lemma `clip_inside`
for exact integers, the next proof needs no case split by type.

```text
theorem next_increases<T: IntRange>(x: T) {
    let n: Integer = IntRange::value(x);
    requires n < IntRange::hi<T>();
    ensures IntRange::value(IntRange::clamp<T>(n + 1)) > n by {
        apply(range::observed(x));
        have IntRange::lo<T>() <= n + 1;
        have n + 1 <= IntRange::hi<T>();
        apply(IntRange::read<T>(n + 1));
        apply(int_range::clip_inside(n + 1, IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}
```

For `Direction`, this proves the step from `Still` to `Forward` increases
the displacement. The premise excludes starting at `Forward`. The same
proof at `uint8` excludes starting at 255.

At an application, resolve the declaration and infer or read the static
type arguments first. A bound never chooses a default type or adds an
overload of an operator. Discharge each bound in one of two ways.

- Forward the enclosing binder's bound or a declared parent. Start with
  one level of parents with the same type argument. Reject cycles and
  duplicate names in one parent list. A child instance requires the
  existing parent instance. It cannot redefine parent members. Qualify
  members by their declaring bound.
- For a known type constructor, select the unique instance by bound declaration
  and [logical type identity](type-values-and-any.md#which-type-does-a-type-value-identify).
  An instance may be declared by the owner of the type or the bound.
  Importing the same declaration twice is harmless. Reject distinct
  implementations for the same key when linking, including through type
  aliases. A [conditional instance](../mdtests/bound_conditional_instance.md)
  covers the whole constructor and requires evidence only on its immediate
  type arguments. The constructor determines each parameter in order.
  Check member signatures and law witnesses at those rigid parameters.
  Reject overlaps with exact instances, nested head patterns and blanket
  instances. This keeps resolution deterministic and strictly decreasing.

Substitute through the verified statement, its operations and its
requirements together. Use the same [typed application](typed-surface.md)
for explicit and inferred arguments. An abstract application identifies
the member and the binder supplying it. At `T = Direction`,
`IntRange::value<T>(d)` selects the very same function as
`displacement(d)`. A call forwarded through `uintn` and a direct call
to the parent at `uint32` must likewise agree. Cache dependencies include
the selected declaration and implementation, including any trusted
assumptions. Changing a law's proof can invalidate a cached verification
without changing the identity of a value.

Two parameters can eventually name the same type. Keep their slots
distinct while checking, without assuming their types or operations
differ. Neither `type(T) == type(uint32)` nor a package
tag provides a bound. Packing a value carries its ordinary logical type
and value. It supplies no implementation table or program authority.
A client choosing between two orders on the same type should pass a
projection or comparator explicitly, or use distinct wrapper types.
For example, using the same record type in a search by key and a search
by timestamp does not change `type(Entry)`.

## The machine integer families

`T: uintn` and `T: intn` are sealed bounds. The parser reserves their
declarations and instances for the built-in library. The compiler
supplies the width operation. The [library](../library/int_range.click)
proves the laws at all ten types. Both imply `IntRange` and `Packable`. The latter retains
its [structural admissibility check](type-values-and-any.md#admissible-values-and-termination).
Proving integer laws cannot make a user type a native word or a function
value packable.

```text
bound uintn<T> extends IntRange<T>, Packable<T> {
    function bits() -> Integer;
    law width() {
        ensures bits() == 8 or bits() == 16 or bits() == 32 or bits() == 64 or bits() == 128;
    }
    law endpoints() {
        ensures IntRange::lo<T>() == 0;
        ensures IntRange::hi<T>() + 1 == 2 * int_range::half_range(bits());
    }
}

bound intn<T> extends IntRange<T>, Packable<T> {
    function bits() -> Integer;
    law width() {
        ensures bits() == 8 or bits() == 16 or bits() == 32 or bits() == 64 or bits() == 128;
    }
    law endpoints() {
        ensures IntRange::lo<T>() == -int_range::half_range(bits());
        ensures IntRange::hi<T>() + 1 == int_range::half_range(bits());
    }
}
```

For a supported width W, `int_range::half_range(W)` returns 2^(W−1).
Its definition is total and returns zero at other inputs. The width
law justifies restricting to the five cases. The modulus M = 2^W is an
`Integer`. Each occurrence of T in one application has one width.

| Guarantee | `uintn` | `intn` |
| --- | --- | --- |
| Concrete types | `uint8` through `uint128` | `int8` through `int128` |
| Inclusive interval | 0 to M − 1 | −M/2 to M/2 − 1 |
| Literal used as arbitrary T | 0 to 255 | −128 to 127 |
| Ordinary comparison of two T values | Order of observations | Order of observations |
| Machine result for `+`, `-`, `*`, unary `-` | Reduce after each operation | Start with named operations |

For each native type use `to_integer` for `value`. Check the endpoints
before exact conversion in `clamp`. For `int8`, prove `read` below −128,
inside the interval and above 127. Prove `rebuild` by the native range
and conversion round trip. Establish these obligations using the existing
concrete operations before exposing the bound. The generic proof cannot
justify the primitives that establish its own premises.

When forwarding from a native bound, `IntRange::value<T>(x)` denotes
the existing observation `to_integer(x)`, including at a symbolic T.
That lets a generic range theorem feed an existing arithmetic proof.
Keep the [unsigned rules](integer-generality.md#unsigned-parameters-and-proofs)
for arithmetic, bits, shifts, division and remainder. Preserve
[existing library calls and proofs](../mdtests/uintn_library.md),
including `integer::bits<T>()`, type arguments, exact observations and
the defining equations opened by `reveal`. Native arithmetic rules require
the sealed operation identity. A user function named `bits` gets no such
rule. A bare `IntRange` supplies no `Packable` evidence, literal conversion,
operators, pointer stride or information about source-language promotions.

### What to prove in the library

One definition now covers both families. It need not know their widths.

```text
function checked_add<T: IntRange>(x: T, y: T) -> Option<T> {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    if s < IntRange::lo<T>() { Option<T>::None } else {
        if s > IntRange::hi<T>() { Option<T>::None } else {
            Option<T>::Some(IntRange::clamp<T>(s))
        }
    }
}
```

Take L and H from `IntRange` and let N = H − L + 1. Each policy below
starts from the same exact sum s.

| Operation | Definition | Signed byte at 127 + 1 |
| --- | --- | --- |
| Checked addition | `Some(clamp(s))` if L ≤ s ≤ H, otherwise `None` | `None` |
| Saturating addition | `clamp(s)` | 127 |
| Wrapping addition | `clamp(L + mod_euclid(s - L, N))` | −128 |
| Exact addition returning T | Require L ≤ s ≤ H, then return `clamp(s)` | Range obligation fails |

The [range library](../library/range.click) keeps pure functions total.
The exact operation is a theorem, `range::exact_add`. At an in-range
sum it proves that the checked result contains the saturating result
and that the observation equals the sum. Outside the interval the
[exact proof fails](../mdtests/range_exact_outside.md).

Use the least nonnegative residue, including for negative inputs.
Derive the range and cancellation theorems once. For example, adding y
then subtracting y with wrapping gives an observation congruent to the
original modulo N. Both observations lie in one interval of N integers,
so they are equal. Apply `rebuild` to conclude equality in T. A native
implementation can use a faster operator after proving agreement with
the model. Expose wrapping where clients want a cyclic operation.

[Concrete signed arithmetic](integer-generality.md#overflow-is-a-property-of-the-operation)
currently wraps at 8 and 16 bits, requires overflow proofs at 32 and 64,
and lacks these machine operations at 128. Defer `(x + y : T)` under
`T: intn` until all widths support an explicit common rule. The candidate
rule requires each intermediate to fit, even when specializing to a
narrow word. At the maximum, cancellation in `(x + 1) - 1` cannot pay
the first obligation. A typed `let` and an inline annotation must retain
identical obligations. Keep each source language's execution rules and
the existing concrete Click meanings.

## One comparison proof across three frontends

For a binary search over records, project each record to a key K. Require
a pure order on K with laws for a strict total order. The following
declaration uses ordinary Click equality **on keys**.

```text
bound TotalOrder<K> {
    function lt(a: K, b: K) -> Bool;
    law irreflexive(a: K) {
        ensures not lt(a, a);
    }
    law transitive(a: K, b: K, c: K) {
        requires lt(a, b);
        requires lt(b, c);
        ensures lt(a, c);
    }
    law total(a: K, b: K) {
        ensures lt(a, b) or a == b or lt(b, a);
    }
}
```

Combine bounds as independent requirements, for example
`K: IntRange + TotalOrder`. Give each distinct bound on K one slot,
even if two requirements imply the same parent. An order on `Direction`
could put `Forward` first. To replace `TotalOrder::lt(a, b)` with
`IntRange::value(a) < IntRange::value(b)`, require a separate proof
that the two orders agree.

Suppose a sorted prefix ends at pivot p, and the comparison reports that
p precedes the target t. For each earlier key k, sortedness gives
`not lt(p, k)`. Apply `total(k, p)`. If k equals p, substitute. Otherwise
`lt(k, p)` holds and `transitive(k, p, t)` proves `lt(k, t)`. By
`irreflexive(t)`, k cannot equal t. Prove this lemma once for arbitrary K.

Today the proof for integer keys can take `lt: fn(Integer, Integer) -> Bool`
and universal premises about that callback. Replacing `Integer` with a
bare type parameter K hits two limits. Click accepts neither `fn(K, K) -> Bool`
as a callback signature nor `forall (x: K)` as a quantifier. A bound
needs neither extension. Its member is a named operation on K. Its law
is a theorem applied to particular terms, so
`apply(TotalOrder::transitive(k, p, t))` replaces instantiation of the
universal premise.

The program interface names the logical key type K, the bound on K and
the projection from a readable record to its key. For generic code,
carry K as a specification type parameter alongside the program type.
Bind it in the sidecar for a concrete operation or forward it from the
enclosing interface. Refuse a missing binding. Never guess K from the
facts about a comparison result. Use the same projection and order in
sortedness and in the contract for each comparison. These choices add
no runtime arguments to the program.

Fix the projection and any configuration for the duration of the search.
Supply permission to read the records. Prove that calls preserve the
observed keys, order and remaining search invariant. A C callback may
increment a separate counter if its contract permits the write and
preserves the model. A comparator that flips direction after each call
cannot justify this proof.

| Program operation on a and b | What the contract has to establish for keys x and y |
| --- | --- |
| Rust `a.cmp(&b)` | `Less`, `Equal`, `Greater` agree respectively with `lt(x,y)`, `x == y`, `lt(y,x)` |
| C `cmp(a, b, ctx)` | Negative, zero and positive results agree with the same three cases |
| C++ `comp(a, b)` | The Boolean result equals `lt(x,y)`. Equivalence needs both directions false |

The common check is [contract refinement](../docs/reference/language/index.md#callback-execution-theorems).
For arbitrary inputs allowed by the interface, the implementation may
demand no more than the interface supplies. Its returned resources and
framed resources must cover the promises. Its writes and possible exits
must be permitted, and its result must satisfy the postcondition.
Calls through the interface use only those promises. Pure law proofs
cannot execute program calls or create permission to read the model.

Keep the exact program declaration, source type arguments, selected
operation contracts, layout and resource bindings where they affect the
proof. Two program types can share a logical key type while having
different ownership or comparison behavior. A program binding supplies
evidence for the explicitly chosen model. It never registers a second
implicit order on K.

### Rust traits

Build on [trait method interfaces](../docs/reference/rust.md#trait-method-interfaces).
Keep the Rust `trait` and `impl` blocks for the program contracts. A
trait can use several pure bounds, or none. A method like `clone` may
allocate and return ownership even if it preserves the modeled value.
Rust selects the trait and implementation. Preserve the trait declaration,
`Self`, trait arguments and method, including the resolved default or
override. Check the generic body against that interface. Check the
default body under it too. Each override must refine the same promises.
In the [Shape example](charon-trial/trait-methods/shapes.rs) the default
`twice` adds two `area` calls. The override on `Circle` returns
`scale + 3`. Both meet the [published bound](charon-trial/trait-methods/shapes.click).
A generic caller cannot unfold the default to claim more.

For a proposed `Ord` interface, tie `cmp`, equality and partial comparison
to the same model. Check the law proofs and the method contracts, or
record the imported assumptions explicitly. Rust accepting an `impl`
does not prove transitivity. A Rust equality that compares only keys is
compatible with unequal Click records. A Rust `Add` implementation likewise
does not establish modular addition, associativity or a particular
output type from its name.

Keep receiver state in the existing object resource. A call through a
supported `dyn` interface sees the model and contract with the concrete
implementer hidden. In the [container proof](charon-trial/generic-container/container.click),
`put` pushes onto a list model and `take` removes its head. The program
proof supplies the borrow, size invariant and capacity. Pure list lemmas
then prove that the result is the inserted value and the list is restored.
There is no need for dynamic dispatch of pure bounds. General associated
items and supertraits require additional importer support. The `Ord`
example is a target for that work.

### C callbacks

Use [named function contracts](../docs/reference/language/c.md#named-function-contracts).
Attach a comparison contract to the exact function pointer with any
fixed parameters. At a call, connect the actual context argument to its
state and supply the required views or ownership. Prove the sign rule for
every permitted pair. Subtracting two unrestricted signed keys may
overflow even when the desired comparison is well defined.

For example, when the callback takes the keys directly, the following
contract works in Click today.

```click
contract int32 ByKey(int32 a, int32 b) {
    ensures result < 0 implies a < b;
    ensures result == 0 implies a == b;
    ensures result > 0 implies b < a;
}
```

Implement `compare_keys` by branching on `a < b` and `a > b` and returning
−1, 1 or 0. Prove these clauses for its body, then establish
`ByKey(&compare_keys)` with `reveal`. A client requiring `ByKey(cmp)`
can call `cmp(p, t)`. A negative result establishes `p < t`. This
supplies `lt(p, t)` in the prefix lemma with K = `int32` and the usual
order. The caller still owes sortedness.

The [existing comparator](../mdtests/c_named_function_contract.md)
requires `0 <= right <= left`. It is sufficient for its demonstrated call.
It cannot supply an order test for arbitrary keys. A function address
can satisfy several contracts. Keep the existing rules for applicable
guarantees and explicit resource selection, such as `step(ByKey)`.
Changing the callback, context or order invalidates use of the old
binding unless the proof establishes the required relationship again.
A function pointer with the same C signature acquires no laws by type.

### C++ concepts and callables

A [C++ function pointer](../docs/reference/language/cpp.md#callbacks-and-nested-calls)
already uses the C contract mechanism within the supported signature
and exception rules. For a callable object, include the receiver and
its state. For example, two objects of the same comparison type may
choose opposite orders with a constructor argument.

A constrained template may require
`std::strict_weak_order<Cmp&, const Entry&, const Entry&>`. Clang checks
the constraint expressions and selects the actual overload, conversions
and specialization. Successful constraint checking alone cannot prove
the semantic ordering laws. Proving agreement with a strict total order
on projected keys suffices for a strict weak order on records, even with
duplicate keys. This is one sufficient model. Other relations can state
the strict weak order laws directly, including transitivity of
incomparability.

The current [generic template exporter](../docs/reference/language/cpp.md#class-templates-verified-once)
rejects concept and `requires` tests in the bodies it verifies once. To
extend it, first support a fixed template body with explicit required
operations. At each instantiation check that the selected operations
refine those contracts, including lifetimes, conversions and exceptional
behavior. Include the concept's own semantic requirements. For example,
`regular_invocable` in `strict_weak_order` requires equality preservation
and forbids modifying the function object or its arguments. If a
specialization or `if constexpr` changes the body, prove the selected
body separately or refuse it. Never infer a proof from the concept name
or from one successful instantiation.

## Implementation and acceptance

- **Bounds.** [Direction](../mdtests/bound_direction.md) implements
  `IntRange` and applies `next_increases`. The
  [forwarding proof](../mdtests/bound_law_forwarding.md) uses declared
  parents. Refuse [loss of information](../mdtests/bound_lossy.md),
  [stronger premises](../mdtests/bound_law_premise.md),
  [circular justification](../mdtests/bound_law_cycle.md),
  [conflicting instances](../mdtests/bound_conflicting_instances.md) and
  [evidence from a type equality](../mdtests/bound_evidence.md).
- **Native integers.** Check [shared addition](../mdtests/range_add.md)
  at and beyond the endpoints and [wrapping cancellation](../mdtests/range_wrap.md)
  with independent parameters. Keep the [unsigned word laws](../mdtests/uintn_word_laws.md).
  [Signed literals](../mdtests/intn_literal.md) have the same range in a
  typed `let` and an inline annotation. A signed machine-result infix
  policy for arbitrary T remains open. The kernel also still refuses a
  concrete nested pure call returning `int128` or `uint128`; the generic
  wrapping cancellation theorem is proved, but a nested 128-bit call
  cannot yet be lowered at an instantiation.
- **Callbacks.** The [shared prefix lemma](../examples/ordered-keys/order.click)
  allows duplicate keys. The [C client](../examples/ordered-keys/search.click)
  separates key views from mutable callback state. The
  [C++ pointer client](../examples/ordered-keys/boolean.click) checks a
  Boolean result in both directions. The negative examples reject a
  [cyclic comparison](../mdtests/ordered_keys_cyclic.md), a
  [stronger precondition](../mdtests/ordered_keys_stronger.md), a
  [changed projection](../mdtests/ordered_keys_changed.md) and a
  [write to a borrowed key](../mdtests/ordered_keys_writes.md).
- **Program selection.** The [Rust crate trait](../examples/ordered-keys/compare.click)
  checks a default method, an override and a stateful `dyn` call against
  the same abstract method contract. The
  [constrained C++ example](../examples/ordered-keys/configured.click)
  checks both selected specializations. Giving them the same direction
  [fails on the second](../mdtests/cpp_concept_selected_overload.md).
  This covers a crate-local trait and concrete overload selection.
  General `Ord` supertraits and proving a dependent constrained C++ body
  once still need importer support.

For changes to lowering, run the affected fixtures, scaling tests,
expansion replay and raise-lower audits. Compare `scripts/audit.sh fact-stability`
before and after. Require no new `differs` entries and
review changes to refusals and path counts. Keep
[trust reporting](../docs/concepts/trust.md) explicit for clients of
imported program interfaces.
