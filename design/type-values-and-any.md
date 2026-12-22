# Type values and `any`

Click implements first-class type values, static type queries and
[packages](../docs/reference/language/index.md#packages).
[C variadic contracts](../docs/reference/language/c.md#variadic-calls) are the first client,
but the same operations work in a theorem that imports no program.

The central rule is that quoting a type commutes with instantiating a
generic declaration. A type value records exactly the distinctions that
survive in a logical type argument. C contracts also need the promoted
source type when several C types share one logical type.

## Verifier design check

Formation, substitution and checking a selected match arm belong to the
fast part. They determine what the written program means. Resolve a type
through the existing lexical and declaration maps, intern a constructor by
its exact immediate child identities, and project a pack by its operand.
Reuse the [kernel type representation](kernel-types.md). Traverse only
the written type or the shared nodes affected by a substitution, once per
node per substitution. Never enumerate types, instantiations, aliases or
facts to decide what an argument contains.

Lowering always emits the same tag test and typed branches for the same
input. Only syntactic constructor reduction may simplify them there.
Checking can use an explicitly selected equality. Finding that equality
belongs in slow search. Expansion must print the selected rewrite and
ordinary match, with enough type information to replay without search.
Report an unsupported payload at the pack, an unresolved type at its use,
and a missing fallback at the match.

Grow unrelated live types, related equality chains and shared nested
applications independently at 16, 64 and 256. Measure construction and
checking work on hits and misses, including a fork with a different tag
assumption. A fixed projection should do constant indexed work. Building
a list of N arguments should take linear work in the arguments and their
new type nodes. Require raise-lower, expansion replay and the before/after
fact-stability audit at each implementation stage.

## The two operations we need

A contract might want to say that its first two arguments have the same
type without knowing which type that is. It might then need the value of
one argument as an `int32`. Those are different operations.

```text
predicate same_kind(a: any, b: any) {
    tag(a) == tag(b)
}

function signed_or(a: any, fallback: int32) -> int32 {
    match a {
        pack<int32>(x) => x,
        _ => fallback,
    }
}
```

A value of `type` identifies a Click type. A value of `any` holds one
value together with its type. Both are specification data. They may be
bound, compared, passed, returned and stored in algebraic datatypes.
Neither has a program layout. No boxing operation runs in the verified C,
C++ or Rust program.

## Which type does a type value identify?

Use the type that Click would substitute for a generic parameter at this
position. This gives a test for every proposed distinction. If a call
instantiates `T` with `A`, a reference to `type(T)` in the body must mean
exactly `type(A)` in the caller. Two calls sharing a typed instance must
agree on every type observation the instance can make.

Write `type(A)` to quote a resolved type expression. The parentheses put
the parser in type syntax, so `type(T*)` and `type(List<T>)` need no
heuristic for distinguishing names, multiplication or comparisons. Use
the same resolution, alias expansion and canonicalization as generic
instantiation. Reject an ambiguous name, a bare type constructor like
`List`, or a type with unsolved inference variables.

| Pair | Result | Reason |
| --- | --- | --- |
| A transparent alias and its target | Equal | Resolution removes the alias. |
| The same declaration reached through two imports | Equal | Both imports select the same checked declaration. |
| Two separately declared enums with identical fields | Unequal | Declaration identity survives resolution. |
| `int32` and `uint32` | Unequal | Signedness is part of the machine type. |
| `int32*` and `void*` | Unequal | A permitted pointer conversion has no bearing on identity. |
| `List<int32>` and `List<uint32>` | Unequal | Applications retain every argument, including phantom arguments. |
| `List<T>` and `List<U>` | Equal exactly when `T` and `U` coincide | The same nominal constructor is injective. |
| C `long` and `long long` lowered to Click `int64` | Equal as Click payload types | The C call must retain rank separately. |

The [Surface parser](../src/surface/parser.rs) keeps exact integer
rank in C declaration heads. [Generic inference](../src/surface/generics.rs)
normalizes each actual argument before binding it or comparing it with a
previous binding. The projection erases rank and maps plain `char` to
the target's byte type, including under pointers and nested applications.
Quotation, packing and generic substitution use that same logical identity.

In the [typedef test](../mdtests/type_values_from_c.md), the result of
`identity(x)` for a `long long` typedef and a parameter declared `long`
can both bind the same `T`. In the [printf test](../mdtests/printf_integer_rank.md)
each parameter still requires its own format. A C prototype comparison
also keeps the original ranks.

A type value contains a canonical key. Retain the checked declaration
environment needed to interpret that key and the provenance needed to
print it in scope. Never use a pretty name, slot number, hash, byte width
or recursively expanded list of fields as identity. Completing a forward
declaration preserves its identity. Conflicting imported definitions must
fail at resolution. A private representation stays private.

Quote only types with an unambiguous Surface interpretation. Internal
operand adaptations such as accepting a truth value in a program Boolean
position do not equate the two kernel types. Where two internal forms
implement one Surface type, resolve the Surface type once before packing
and normalize the operand by the same rules as an ordinary typed argument.
If an internal distinction matters to substitution, it needs a distinct
round-trippable spelling before it can be exposed.

### Three expressions that look similar

```text
let x: int32 = 7;
let a: any = pack(x);
let b: any = pack(a);

type_of(a) == type(any)
tag(a)     == type(int32)
tag(b)     == type(any)
```

`type_of(e)` quotes the static type inferred for the expression. It is
an unevaluated type query, with ordinary name and type checking. It
creates no read, grants no view and cannot supply a missing expected
type.
`tag(a)` inspects one package. It always has the same meaning, including
inside generic code. Implicit packing or automatic flattening would break
the last equation when a generic function is instantiated at `any`.

A computed value of `type` may appear in a list or an equality. It cannot
appear in a type annotation, select a generic instance, or become an
argument to `sizeof`. There is no operation that turns an arbitrary term
back into a type. In particular `type(type)` is an ordinary closed value
of `type`. It introduces no quantification over universes.

## Generics and substitution

Keep [the existing inference and theorem rules](../docs/reference/language/grammar.md).
Infer type arguments from static argument types. Check the generic body
under rigid binders and preserve the existing checks on concrete theorem
instances. A type parameter in a quotation refers to its lexical binder.

```text
function element_kind<T>(xs: List<T>) -> type {
    type(T)
}

function box_value<T: Packable>(x: T) -> any {
    pack(x)
}

predicate same_type<T, U>(x: T, y: U) {
    type(T) == type(U)
}
```

An empty `List<int32>` suffices to infer `T` in the first example.
In the second, an argument statically typed `any` infers `T = any`,
even if a premise states `tag(x) == type(int32)`. An argument of type
`type` likewise infers `T = type`. Passing `type(int32)` to a parameter
declared `k: type` cannot infer an otherwise unconstrained `T`. Keep
rejecting ambiguous and conflicting calls.

**Rigid for checking does not mean provably distinct.** In the third
example the two parameters have separate binder keys. A caller can still
supply `int32` twice. Folding unequal keys to false would prove a false
theorem. Distinguish syntactic identity from known disjointness.

- Identical terms give true, including `type(T) == type(T)`.
- Distinct fixed outer constructors or nominal declarations give false,
  even with open children. For example `type(List<T>) != type(int32)`.
- Equal application heads permit congruence and injectivity on their
  arguments. Compare closed canonical keys directly. For open applications,
  expose a selected argument equality on demand, avoiding eager expansion.
- Otherwise keep the comparison symbolic. In particular `type(T) == type(U)`
  and `type(T) == type(int32)` are ordinary propositions. A generic proof
  needs evidence to use either polarity.

Substitution must commute with quotation, packing and typed patterns.
For a substitution S, substituting in `type(List<T>)` gives
`type(List<S(T)>)`. Substitute in retained type operands, branch binders,
result types, proofs and cache keys together, even when the type parameter
does not occur in the result type. Nested binders named `T` must never
capture one another. Generic code can now branch on types, so an
optimization that assumes all instances have identical behavior needs
an independent justification.

For example, for packable `T` and `U`, if `x: T` and `y: U`, then
`recover(pack(x), y)` has static type `U`. At `T = int32, U = uint32`
it returns `y`. At `T = U = int32` it returns `x`. Both reductions must
agree with substituting into the original match. Reducing to the fallback
when checking the generic body would silently change the second result.

A premise `type(T) == type(int32)` does not change the static type of
`x: T`. To use integer arithmetic, match `pack(x)` against
`pack<int32>(i)` and use `i` in that arm. The resulting term is well
typed on every path. Equality can establish that this arm is taken.
There is no general cast between arbitrary types.

### Why keep type arguments separate from value arguments?

A parameter `k: type` can select a branch, but a signature such as
`read(k: type, a: any) -> k` would make the result type depend on a
value. In particular, `k` might be a conditional decided by a proof.
That would make type checking depend on evaluating arbitrary terms.
Instead, a caller supplies an ordinary typed argument from which Click
infers the result type, as in `recover` below. A caller that needs to
choose a type without such an argument would benefit from explicit
generic arguments in a separate language change. Do not infer them
by reading the contents of a package or by searching for a tag equality.

## Packing and elimination

Model `any` as a disjoint union of the admitted value domains. Form
`pack(x)` from the checked type and value of `x` together. A caller
cannot provide a different tag. There is no implicit conversion to or
from `any`, and no default payload on a mismatch.

```text
function recover<T: Packable>(a: any, fallback: T) -> T {
    match a {
        pack<T>(x) => x,
        _ => fallback,
    }
}

recover(pack(x), x) == x
recover(pack(7 as int32), 9u32) == 9u32
```

Use a typed match to bind a payload. The pattern names a
statically resolved type, including a parameter or an application. It
binds no fresh type variable. Check all arms at one result type, require
a final wildcard and try arms in source order. A `pack<T>` arm before a
`pack<int32>` arm wins when `T` becomes `int32`. Instantiation must
preserve that order even if two patterns become identical.

The successful branch binds a fresh `x: T` and supplies `a == pack(x)`
and `tag(a) == type(T)`. The failure branch supplies the tag inequality.
A symbolic match retains its scrutinee and branches. The implementation checks each pattern as a match on
`unpack<T>(a): Option<T>`. This total operation can also be written
directly and appears in expanded proofs. Only the `Some` arm can select
a payload, even for an empty domain. Branch facts and bindings do
not escape. Matching against the original type returns the original value.

Equal packages have equal tags. Disjoint tags imply unequal packages.
At the same static payload type, packing preserves and reflects logical
value identity. Use the kernel's substitutive equality, including pointer
provenance. C comparison, byte equality and IEEE floating comparison are
unsuitable substitutes. With distinct open payload types, keep package
equality symbolic until a common typed match makes the comparison legal.

### Admissible values and termination

Start with first-order data that have a stable logical identity and can
be bound and raised in a generic proof. Include machine integers, modeled
pointers, mathematical integers, `type`, `any` and eligible algebraic
data. Extend the generic argument and field checks together. Exclude
resources, propositions as proof evidence, functions, unsized objects,
and values whose equality or replay has no such interpretation. Quoting
a pointer type does not require packing its pointee.

Check eligibility at a generic declaration against the entire domain of
its parameters. Use `T: Packable` when the domain could
include ineligible values. This is a built-in formation check, with no
user implementations or search. Propagate the requirement to callers.
For a datatype, compute a summary at declaration time from its stored
fields. For example `List<T>` needs a packable `T`, even for `Nil`, while
a phantom parameter contributes only to identity. Solve mutually
recursive summaries together. An already restricted parameter domain
that implies eligibility needs no extra annotation. Never silently narrow
the instances of an existing declaration. Quotation alone needs no packing
bound.

Interpret recursive data and packages as finite trees built by constructors.
A package can contain another package or a list of packages. Do not admit
function spaces over `any` as payloads, negative recursive occurrences, or
cycles manufactured through equations. For instance, packing all predicates
on `any` with faithful recovery would inject the power set of `any` into
`any`. The first-order restriction avoids that problem. A pointer is a
leaf in this model.
Keep existing datatype grounding checks. Treat unpacking as providing no
structural decrease by itself. In particular a recursive call on a value
recovered from an opaque package needs an independently checked measure.

Packing a pointer preserves its address and provenance only. A later read
requires ordinary memory authority at the selected state. Track dependencies
through packing, matches and generic calls so a hidden pointer cannot make
a memory-dependent function appear pure across writes. Packing never
copies an ownership resource or prolongs a borrow.

## C variadic contracts

[The frontend](../src/languages/c/variadic.rs) resolves the library's
[VarArg](../library/c/stdarg.click) and attaches a promoted C type to
each package. [The parser](../src/surface/parser.rs) gives `...args` the
type `List<VarArg>`. The [stdio helpers](../library/c/stdio.click)
check the descriptor and package. For streams, `stdio::format_accepts`
checks the format against the descriptors and `stdarg::well_typed` checks
all the tags. For buffers, `stdio::buffer_fields` matches packages as it
constructs the output plan. The [snprintf interface](../library/c/snprintf.interface.click)
handles literal and variable formats under its source name.

A bare `List<any>` works for a language whose argument identity survives
lowering. On the hosted C target consider these calls.

```c
long l = 1;
long long ll = 1;
printf("%ld", l);
printf("%lld", ll);
printf("%ld", ll);   // wrong rank
```

All three payloads can be the same Click `int64` value. The first and
third must be distinguishable. Attaching hidden source history to
`type(int64)` would let equal Click values behave differently inside the
same generic instance. Choosing a rank by inspecting the format would
also make the argument depend on the library function being called.

**Keep C's promoted type alongside the package.** Retain `List<VarArg>`
as the contract boundary, replacing the payload-specific sum with one
uniform constructor. In schematic library syntax,

```text
spec enum VarArg {
    Arg(CArgType, any),
}
```

`CArgType` describes the promoted C argument. Give it a canonical
description for the supported subset, including integer rank and sign,
plain character pointers and relevant pointee qualifications. Normalize
typedefs to their targets. Extend pointer descriptors with the resolved
pointee identity as support grows. There is no requirement to model every
C type before the first migration. Refuse an argument whose required
distinctions cannot yet be represented.

1. Apply C conversions once. For example a narrow integer promoted to
   `int` gets the descriptor for `int` and an `int32` payload. Capture
   plain `char *` before converting it to the Click byte view.
2. Build both components from that same checked promoted argument.
   Resolve ordinary library constructors from the declaration environment
   instead of mirroring a payload schema in Rust. Keep the format string
   out of this operation.
3. In Click, check the descriptor required by the conversion and match
   the package at the expected payload type. Treat a malformed pair built
   in a specification as a failed conversion. No descriptor licenses an
   unchecked projection. For `%s`, still require the caller's C-string view.

This retains a C-specific vocabulary, at the cost of two checks. It also
lets a contract that only forwards values ignore rank. If Click later
gives each promoted C type its own distinct generic identity, reconsider
`List<any>` and remove the redundant descriptor. Do not change the meaning
of `type` just for printf.

## Implementation and acceptance

1. **Type values.** Add the Surface and kernel forms together, including
   quotation in generic bodies, substitution, equality, printing and
   replay. Verify an empty generic list reports its element type. Reject
   a proof of `type(T) != type(U)` with no premise, and exercise equal
   and unequal instances of the same declaration in both cache orders.
   Test aliases, shadowing, same-shaped declarations in separate modules,
   nested and phantom arguments, and recursive types.
2. **Packages.** Add construction, `tag` and typed match together. Prove
   `recover(pack(x), y) == x` for arbitrary `x, y: T`. Test a mismatched
   fallback, overlapping generic patterns, nested packages, an abstract
   package with a known tag, and a pointer read refused without a view.
   Reject an unguarded projection, a fabricated tag, and recursion that
   hides its unchanged argument in a package.
3. **C migration.** Change argument construction, library definitions,
   clients and documentation together. Keep `...args` syntax. Verify a
   user-defined contract receiving an `int *`, both matching rank examples
   above, and refusal of the crossed ranks. Preserve the literal and
   variable format proofs, truncation and terminator guarantees, and
   refusals for missing string views. Audit expanded call steps for the
   original callee name and argument order. Document the source break
   for callers that pattern-match the old variants.
4. **Stdio cleanup.** Once the representation is stable, share conversion
   checks across printf, fprintf and snprintf. Separately investigate
   which of `n`, `count`, `lengths` and `fields` can be derived from
   selected inputs. Type information alone supplies neither string lengths
   nor memory views.

## What a buffer call can infer

The buffer and stream contracts share the final decimal conversion
check. At the last byte of a directive, `stdio::conversion` calls
`stdio::format_accepts` with one byte left, one argument and the number
of `l` modifiers already consumed. Only an accepted directive can return
to the text state on that byte. The buffer parser handles literal percent
separately because it consumes no argument. The stream permits unused
arguments. The buffer plan must consume every argument and string length.

| Input | Source at the call |
| --- | --- |
| `n` | The [ordinary value-parameter lookup](../src/kernel/functions.rs) selects the length of a literal or a unique held format view. Other map entries can still be explicit. |
| `count` | A valid plan fixes this to the number of string lengths. The [iterated view](../src/surface/validation/definition_validation.rs) needs an `int32` parameter or literal as its upper bound. A list-length expression cannot supply that bound today. |
| `lengths` | The caller selects a length for each string and proves the corresponding view. A promoted pointer can name strings of different lengths in different states. |
| `fields` | The format and argument values at call entry, together with the lengths, determine the plan. The contract checks the selected plan by equality. |

Keeping `fields` as a checked witness gives the caller an exact name for
the plan in the postcondition about each output byte. Substituting
`old(buffer_fields(...))` throughout the postconditions makes even a
literal-byte proof instantiate a different quantified fact. A computed
entry value with a reusable name would address that issue for contracts
in general. No formatter-specific name or input inference is needed in
the C frontend.
