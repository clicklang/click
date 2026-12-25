# Integer arithmetic in specifications

The inference cleanup started at `e85f9533c7`, after arithmetic inference
in generic calls and type observations, inline type contexts and the
[PCG migration](../examples/pcg/pcg-basic/pcg_basic.click). All five steps
of the [inference cleanup](#inference-cleanup-and-acceptance) are implemented.
The [language reference](../docs/reference/language/index.md#integer-specification-arithmetic)
describes the current rules. All six steps for
[unsigned parameters and proofs](#unsigned-parameters-and-proofs)
are implemented. The [library](../library/integer.click) exposes the
queries and conversions, wrapping functions and checked laws. See
[arithmetic](../mdtests/uintn_library.md) and
[bitwise, shift and division proofs](../mdtests/uintn_word_laws.md)
for generic and concrete use.

The [native bounds](typeclasses.md#the-machine-integer-families)
`uintn` and `intn` share [range and conversion proofs](../library/int_range.click).
Import `click::range` for the [addition policies](../library/range.click)
on either family or any other `IntRange` instance. A signed parameter
supports exact observations and comparisons. Use named functions when a
signed operation needs a machine result.

## Design check

- **Part** — Fast Surface elaboration, generic instantiation and printing.
- **Why** — An expression must have a meaning before Click can ask whether
  its result fits or its proof succeeds.
- **Fast** — Look up a binding by lexical name, a signature by resolved
  declaration, a substitution by binder and an operation by format and
  operator. Visit the expression once to collect constraints and once to
  check them. Reuse resolved children. No enumeration of candidate types,
  overloads or facts. Measure deterministic work at 16, 64 and 256 unrelated
  declarations, operands in a sum and arguments sharing one parameter,
  including a conflict at the last argument.
- **Slow** — No new search. Existing tactics can prove bounds. Expansion
  retains type arguments, observations and arithmetic contexts sufficient
  for replay without inference from proof facts.
- **Fact stability** — Read no facts to select arithmetic. A bound can
  discharge an overflow obligation. It cannot replace a wrapping operation
  with an exact one. Test the same term in two forks with different bounds.
- **Failure** — Identify the ambiguous operator or conflicting operand and
  show both the exact and the applicable machine spelling. Reject an
  unsupported operation at its selected type.

## Recommendation

Give authors a local way to specify the type of a calculation. Use
ordinary generic calls for operations whose behavior needs a name.
Keep the proof of a law separate from both decisions.

The table uses `x = 4294967295`, the largest `uint32`.

| Expression | Result | Reason |
| --- | --- | --- |
| `x + 1 > x` | true | Arithmetic in this comparison is exact. |
| `(x + 1 : Integer)` | 4294967296 | Add the mathematical values. |
| `(x + 1 : uint32)` | 0 | Add at the indicated width. |
| `to_integer(x + 1)` | 0 | Observe the machine result after addition. |
| `integer::wrapping_add(x, 1)` | 0 | Infer the format from the typed operand. |
| `integer::wrapping_add<uint32>(1, 2)` | 3 of type `uint32` | Supply the format when neither operand supplies it. |

The first four rows explain why choosing the width of `x` everywhere
would be a breaking change. In a contract for a wrapping implementation,
`ensures result == x + 1;` currently rules out wraparound. Changing it to
a modular equality would silently weaken the guarantee. Conversely,
making every sum exact and converting only at the end would move overflow
checks and change the values of intermediate machine operations.

Click already accepts the following local type context.

```text
uint32 add(uint32 x, uint32 y) {
    ensures result == (x + y : uint32);
}
```

It requires no library import or unfolding step. It also scales to a whole
expression. Compare the [older generator step](../mdtests/wrapping_arithmetic_keeps_its_c_meaning_under_integer_arithmetic.md)
with its inline postcondition.

```text
ensures result == (state * 6364136223846793005u64 + inc : uint64);
```

Both operations are modular. Putting a type on just the product would
leave the outer addition exact in the comparison. Test this with a product
that fits and an addition that wraps.

## Why inference feels inconsistent

The [machine integer design](machine-integers.md) unified kernel formats.
Surface still makes part of the decision while parsing.
[The arithmetic rewrite](../src/surface/parser/spec_arithmetic.rs) looks
through arithmetic and branches, classifies some operands as unknown,
and inserts observations. [Scalar validation](../src/surface/validation/type_validation.rs)
also passes an `expected_integer` flag. A parser can recognize a sum before
it knows the type of a field selected from a generic datatype.

[Integer inference](../src/surface/integer_inference.rs) shares the
decision across positions. An unannotated binding keeps an explicit
calculation context and makes a literal-only calculation exact.
[Declaration expansion](../src/surface/validation/constructor_inference/arithmetic.rs)
collects constraints from independent arguments using resolved signatures
and lexical bindings. A direct type parameter can defer a numeral, sum or
branch until another occurrence fixes the domain. A constructor can also
take it from an expected field type. Record the choice as the same typed
expression the author could write. A static query and an evaluated package
use the same decision. Only the package needs the value.

### Extracting a binding

At a given occurrence, elaboration must determine both a type and a
computation. Extracting that computation into a fresh binding at its
resolved type preserves the value, intermediate operations, type identity
and definedness obligations. Keep the same lexical scope, program point,
evaluation mode and path conditions. Moving a division out of a guarded
arm, evaluating the operand of a static type query, or moving a load across
a store is outside this guarantee.

For `x: uint32`, extracting `x + 1` from `ensures x + 1 > x;` gives
`let next: Integer = x + 1;`. Extracting it from
`ensures result == (x + 1 : uint32);` gives `let next: uint32 = x + 1;`.
An untyped `let next = x + 1;` cannot choose between them. Never infer the
initializer from later uses. An extraction tool can omit the annotation
only when independent inference gives the same computation and the same
use-site instantiation. This matters even for a bare literal whose type
came from its argument position.

The invariant for integer calculations is that
`let v: T = e;` and `let v = (e : T);` agree, including refusals. A
conversion belongs in the expression. These examples use `x = 4294967295u32`.

| Initializer | Baseline | After step 1 |
| --- | --- | --- |
| `let w: uint64 = x + 1;` | Adds at 32 bits, then widens zero | Reject the mixed widths, as for `(x + 1 : uint64)`. |
| `let w = (x + 1 : uint32) as uint64;` | 0 | 0 |
| `let w = ((x as uint64) + 1 : uint64);` | 4294967296 | 4294967296 |

Preserve the old operation in migrations. For example, a promoted sum of
two bytes bound at `int32` needs both operands converted to `int32`.
Choosing `uint8` for the sum and widening afterwards would change 256 to
zero. For a calculation with several operators, retain each intermediate
domain and any associated signed range checks.

### Synthesize a type or check against a context

A variable, suffixed literal, resolved call, cast or explicit context
supplies an independent type. A flexible numeral, arithmetic expression
or branch may need an expected type. Use a single procedure to distinguish
these cases when checking a binding, inferring a generic argument, querying
`type_of` or computing the key for `pack`. Keep context selection separate
from the consumer's evaluation obligations. A typed expression has the
same type even when the facts needed to evaluate it are absent.

At the baseline, `identity(x + 1)`, `type_of(x + 1)` and `pack(x + 1)` all
select `uint32`, while a plain binding requires an annotation. The following
examples show the current rule for `identity<T>(x: T)` and
`first<T>(a: T, b: T)`.

| Expression | Inference after the ambiguity migration |
| --- | --- |
| `identity(x)` | `uint32` |
| `identity(x + 1)`, `type_of(x + 1)`, `pack(x + 1)` | Request the arithmetic domain. |
| `identity((x + 1 : Integer))` | `Integer` |
| `identity<uint32>(x + 1)` | Check the argument at `uint32`. |
| `first(x, 1)`, `first(1, x)` | Check the literal at `uint32`. |
| `first(x + 1, x)`, `first(x, x + 1)` | The independent occurrence of `x` fixes `T`. |
| `first(x + 1, x + 2)` | Request a type. |
| `first(1 + 2, a)` with `a: uint8` | Check the sum at `uint8`. At the baseline it defaulted early to `int32` and conflicted. |

The [migration](../mdtests/generic_arithmetic.md) fixed the previously
selected domains before changing inference. Queries, packages and proof
calls keep their machine widths. Promoted byte sums convert both operands
to `int32` before adding, preserving 256 at the boundary. A mixed-width sum
widens its operand first. Separation proofs in the string examples and
memory fixtures keep their `int32` index calculations. A signed sum still
owes its intermediate range checks when evaluated.

The [literal migration](../mdtests/generic_arithmetic_defaults.md)
gives `let n = 1;`, `identity(1)`, `type_of(1)` and `pack(1)` the same
`Integer` domain. The rule includes literal-only calculations of any size.
For example, `pack(2147483647 + 1)` holds the exact value 2147483648.
The [package match](../mdtests/generic_arithmetic_literal_values.md)
distinguishes `pack(1)` from `pack((1 : int32))`. The latter spelling
preserves the original tag, including for an `int` argument of a variadic
C call. Use `identity<int32>(1)` or `let n: int32 = 1;` to preserve that
machine type at other sites.

### One rule for checking a calculation

A type context checks the expression as if it were the right hand side of
a fresh typed binding. This is an equivalence of values, obligations and
types. It introduces no extra evaluation or program point.

1. Resolve the operands and operator family. Pointer offsets, floating
   operations and overloaded source-language operators keep their own rules.
2. For integer `+`, `-`, `*` and unary minus, pass the selected domain
   down through arithmetic, parentheses, both conditional branches and
   match results. Check guards and scrutinees independently. `old` and
   `at` select state and preserve the requested domain.
3. A written type context wins inside its parentheses. A call checks
   each argument at its declared parameter type. A binding checks its
   initializer independently of later uses. These boundaries stop the
   surrounding context from changing an inner operation.
4. In an exact context, observe each machine value once at the boundary.
   In a machine context, check each operation at that format, including
   intermediate overflow. Do not silently narrow an already typed value.
   Unsuffixed literals must fit, including the magnitude with its unary
   sign in a signed minimum. A suffix fixes an operand's type. It cannot
   force the surrounding comparison to wrap.
5. Without a domain, a variable or a resolved call already has its type.
   A bare unsuffixed numeral or a sum of unsuffixed numerals takes
   the `Integer` default only after constraint collection. A default
   cannot resolve an [ambiguous sibling](../mdtests/generic_arithmetic_literal_ambiguity.md).
   An expression involving an `Integer` operand and integer arithmetic
   can only be exact.
   If machine arithmetic and exact arithmetic are both possible, require
   the author to choose. Use this rule consistently for an untyped
   initializer, an unconstrained generic argument, `pack` and `type_of`.
   For example, `type_of(x + 1)` requires the same choice as an
   untyped binding.

Retain existing exact contexts for arithmetic in comparisons and measures.
Comparing two plain machine values does not invent an arithmetic operation.
A machine parameter, result, typed binding, fold accumulator or stored field
supplies its declared domain. Preserve the existing separately specified
rules for indices, `defined`, casts, division, remainder, shifts and bitwise
operators. Such an operation forms a boundary for exact arithmetic.
For example, `x / y + 1` in a comparison observes the machine quotient
before adding one. Keep the opaque zero-divisor result in specifications
and the checks on executed division.

An explicit observation such as `to_integer(x + y)` requests a machine
operand and preserves the existing machine conversion rules inside it.
To observe before adding, write `to_integer(x) + to_integer(y)`.

Consider requiring an independently typed cast operand in a separate
compatibility review. Preserve the present promotion rule during this work.
A cast converts a value. A type context selects operations inside it.
For `a, b: uint8`, `(a + b : uint8)` uses byte addition.
`(a + b) as uint8` keeps the promoted addition and the existing conversion
rules. Even if the final bits agree, an intermediate observation can tell
the difference. With `a = 255` and `b = 1`, the comparison
`(a + b : uint8) + 1 == 1` holds, while `a + b + 1 == 1` fails.

### Overflow is a property of the operation

| Domain | Contract for the four arithmetic operators |
| --- | --- |
| `Integer` | Exact, unbounded |
| Unsigned 8, 16, 32, 64 and 128 | Reduce modulo 2 raised to the width |
| Signed 8 and 16 | Preserve Click's native narrow modular operators |
| Signed 32 and 64 | Preserve the signed range obligation on each operation |
| Signed 128 | Support type identity and existing operations. Refuse missing arithmetic until implemented and tested. |

This preserves a real asymmetry. In particular, `(x + 1 : int32)` at
`INT_MAX` owes a false range condition. It cannot implement signed
`wrapping_add`. A signed wrapping operation must explicitly use the
unsigned word of the same width and interpret the resulting bits as
signed, as [Rust's i32 helper](../library/rust/i32.click) does today.
A saturating operation clamps the exact result. A checked operation
returning an option tests representability before conversion. Each
deserves a different name if exposed. A proof of `defined` for unsigned
addition alone never says that the exact sum fits.

These arithmetic contexts apply to specification syntax. Executed C promotions,
C++ conversions, Rust panic checks and C variadic descriptors stay with
their frontends. A byte calculation in Click cannot establish that C added
two bytes without promoting them.

## Which calls should take `<uint32>`?

Use type arguments to instantiate declarations. Write a type context to
select the meaning of an infix expression. The distinction matters even
when both produce the same concrete term.

```text
function wrapping_add<T: uintn>(a: T, b: T) -> T {
    a + b
}
```

This is ordinary Click library code. The declared result gives
the body its machine context. The bound guarantees unsigned modular
addition. A user-defined function with the same signature and body gets
the same behavior. There is no name check for `integer::wrapping_add` in
the verifier.

| Call | Decision |
| --- | --- |
| `wrapping_add(x, y)` with two `uint32` variables | Infer `T = uint32`. |
| `wrapping_add(1, x)` and `wrapping_add(x, 1)` | Infer from `x`, then check the literal. |
| `wrapping_add(x + 1, y)` with `y: uint32` | The fixed argument type from `y` checks the first argument at `uint32`. |
| `wrapping_add(x + 1, x + 2)` | Both sums await a domain. Supply an explicit type argument. |
| `wrapping_add(1, 2)` | No format supplied. Ask for `<uint32>` or a typed operand. |
| `wrapping_add<uint8>(255, 1)` | Returns the byte zero. |
| `wrapping_add<uint8>(256, 0)` | Reject the out-of-range input before doing arithmetic. |
| `wrapping_add(x, 1u64)` with `x: uint32` | Conflicting formats. Neither argument wins. |
| `wrapping_add<uint64>(x, 1)` with `x: uint32` | Reject. Write the intended conversion on `x`. |
| `wrapping_add<uint32>(1, 2) == 3` | The comparison cannot change the instance. |

**Inference order.** Resolve the declaration and arity first. Bind all
explicit type arguments or none. Collect constraints from arguments with
independent types, including typed literals, variables, ascriptions and
known constructor heads. Unify repeated occurrences using the canonical
logical type keys from [type values](type-values-and-any.md). Defer a
bare numeral, a context-dependent sum or a branch awaiting its result
type until its formal parameter is known. Check all deferred operands
against the substitution. Do not infer a missing machine format from the
call's result context, from the magnitude of a literal, from a tag or from
a proof premise. Apply the literal default only to a still
unbound, unconstrained parameter. An unsigned bound leaves multiple
formats possible and requires an explicit choice.

Use `f<T>(...)` on pure functions and predicates, and the same application
under `apply` and `reveal`. Resolve nested type syntax as for
`unpack<List<uint32>>(a)`. Recognize a call only with a complete type list
and argument list, preserve comparison and shift parses, and reject a
genuinely ambiguous spelling. Keep every type argument in the retained
application, including parameters absent from its result. Inferred and
explicit calls to the same instance share a key. Swapping two type
arguments, or changing signedness, can select another instance.

**Bound and proof rules.** The first useful bound is `uintn` for unsigned
machine integers. The earlier [library decision](machine-integers.md#library)
declined generic theorem families. A single declaration can now cover
the unsigned formats. The compiler checks membership in the two native
families and supplies their widths. Each native format is packable, and
the library proves each instance's laws. Users can implement `IntRange`
for their own types without granting native operations.

Keep membership separate from operation availability. In particular,
`uint128` is an unsigned integer. The [width matrix](../src/surface/tests/width_uniformity.rs)
checks arithmetic, bitwise operations, shifts, division and remainder at
all five unsigned widths. A temporary bound naming a subset would leak
an implementation gap into public signatures.

Check the generic body once under rigid parameters. A closed numeric
literal used as `T` must fit every member, so `1` works for unsigned
formats and `256` fails if bytes are possible. An equality of type
values cannot license an operation on unbounded `T`. Carry the operator,
its parameter and its overflow rule symbolically until substitution.
Specialize before concrete lowering and reuse the existing per-instance
checks. If an abstract proof needs an arithmetic fact, it needs a uniform
justification or a checked premise. Never install a theorem just because
all currently observed instances pass. The [unsigned proof rules](#unsigned-parameters-and-proofs)
explain which arithmetic facts follow from the bound.

### Type values make the decision observable

```text
type_of((x + 1 : Integer)) == type(Integer)
tag(pack((x + 1 : uint32))) == type(uint32)
type_of(integer::wrapping_add<uint32>(x, 1)) == type(uint32)
```

A type query checks its operand without evaluating it. Packing checks
and evaluates the operand, including its obligations. For example, the
type of a well-typed signed addition is still `int32` when executing
that addition would overflow. Packing that value would require evidence
of definedness. A generic `T` in `(a + b : T)` is a lexical type
parameter. A value `k: type` cannot appear there. To compute on a payload
with a known format, match `pack<uint32>(x)` and use the typed binder.

## Which library names survive?

[integer.click](../library/integer.click) provides `wrapping_add`,
`wrapping_sub` and `wrapping_mul` for `T: uintn`. The C, C++ and Rust
[integer examples](../examples/integer-languages/) use the same
definitions at both 32 and 64 bits. The
[six original names](../mdtests/uintn_legacy.md) still open in one step.
Adding other widths therefore needs no extra library name.

| Kind of declaration | Policy |
| --- | --- |
| Ordinary mathematical statement | Use `Integer` and observations. Avoid a width parameter. |
| Modular expression at a known type | Prefer `(e : uint32)` or a typed binding. |
| Operation reused across widths or selected by a generic caller | One bounded definition such as `integer::wrapping_add`. |
| Source-language method like Rust `u32::wrapping_add` | Keep the source interface. Share the specification body where semantics agree. |
| Existing width lemmas used by `apply` | Keep the names and statements. Use a generic proof when the width is incidental. |
| Layout-specific law, such as packing two bytes into a word | Keep the widths in the statement and name where they convey information. |

Leave the six definitions available. An opaque function can require a
`reveal`, so replacing its body with another opaque call may break proofs
that reveal it once. Require old proofs and expansions to replay before
turning any old name into an alias. Do not generate a library at startup.
The [width matrix](../src/surface/tests/width_uniformity.rs) remains the
right place to test proof coverage across formats.

## Inference cleanup and acceptance

1. **Unify typed bindings and inline contexts.** Use the same check for
   integer initializers and inline calculations. Cover theorem, contract,
   expression and proof bindings, including `old`, `at`, branches and calls.
   Pin mixed-width refusals, same-width overflow and both explicit
   widenings. Migrate affected examples and tests to their old operations.
2. **Share inference.** Route bindings, generic arguments, `type_of` and
   `pack` through a common type decision with explicit context and default
   policy. Keep the current unconstrained defaults and refusals during
   this refactoring. Test literals in both argument orders, conflicts,
   scopes, generic fields, static queries and evaluated packages.
3. **Allow explicit generic calls.** A [written list](../mdtests/explicit_generic_calls.md)
   supplies every parameter in declaration order, even one that appears
   only in the body. [Calculations](../mdtests/explicit_generic_arithmetic.md)
   at a direct parameter read its written domain. Keep the inference
   defaults for omitted lists. Preserve comparisons, shifts, nested type
   applications and proof replay. Check [both orders](../mdtests/explicit_generic_order.md)
   when reusing instances.
4. **Require an arithmetic choice at ambiguous sites.** Inventory old
   instances and insert explicit domains before changing inference. Defer
   context-dependent arguments until independent arguments have fixed the
   substitution in [either order](../mdtests/generic_arithmetic_inferred.md).
   Refuse [two sums](../mdtests/generic_arithmetic_two_sums.md) and
   ambiguous [queries](../mdtests/generic_arithmetic_ambiguous_query.md)
   and [packages](../mdtests/generic_arithmetic_ambiguous_pack.md).
   Keep [literal range checks](../mdtests/generic_arithmetic_inferred_range.md)
   and [evaluation obligations](../mdtests/generic_arithmetic_inferred_overflow.md).
5. **Standardize literal defaults.** Default unconstrained literals and
   literal-only sums to `Integer`. Pin existing [package tags](../mdtests/any_package.md)
   and [generic instances](../mdtests/generic_arithmetic.md) before changing
   inference. Compare [inferred and written types](../mdtests/generic_arithmetic_defaults.md)
   and [evaluated payloads](../mdtests/generic_arithmetic_literal_values.md).

For each semantic change compare accepted inputs and obligations, including
the [exact refusal](../mdtests/wrapping_arithmetic_written_as_integer_arithmetic_is_refused.md)
and its wrapping twin. Check the cross-language fixtures, width matrix,
scaling tests, expansion replay, raise-lower and before and after
`scripts/audit.sh fact-stability`. Track diagnostic differences, refusals
and path counts separately.

The generator and both red-black tree proofs now use concrete machine
expressions. Keep signed overflow policy separate from the unsigned laws.

## Unsigned parameters and proofs

### Design check

- **Part and reason** — Fast declaration checking, instantiation, evaluation
  and proof checking assign and preserve the meaning of each operation.
  Smart tactics may select a law or its premises in the slow part.
- **Fast** — Index declared bounds by lexical type parameter and resolve
  applications by declaration and ordered type arguments. Check only the
  written expression, selected proof terms and cited evidence. Never search
  for an implementation, walk the fact store or enumerate the product of
  argument formats. Measure deterministic work with 4, 16, 64 and 256
  unrelated declarations and with increasingly long argument lists.
- **Slow** — Reuse the existing 2,000,000-unit smart budget. Expansion must
  state the selected law, premises and arithmetic contexts so the explicit
  proof checks without search. Retain the smart budget diagnostic on
  exhaustion.
- **Fact stability** — Type formation and operator selection read no proof
  facts. Proving a range can justify an exact reading of a modular operation.
  The producer stays modular. Compare raise/lower, path counts and refusals
  in the two forks.
- **Failure** — Distinguish an unsatisfied bound, a literal outside the
  domain, mismatched operands, a missing arithmetic context and an unpaid
  proof obligation. A failed proof cannot silently restrict the domain.

### Domain

`T: uintn` quantifies over `uint8`, `uint16`, `uint32`, `uint64` and
`uint128`. The bound supplies no default width, conversion or runtime tag.
Each occurrence of `T` denotes the same type. Two independent parameters
may be equal or different. The bound implies `Packable` and `IntRange`. It does not
authorize access through a pointer, fix a pointer stride or imply a
relationship with a source language's promotion rules.

For a fixed but arbitrary member let `W` be its bit count and `M = 2^W`.
The queries `integer::bits<T>()`, `integer::modulus<T>()` and
`integer::max<T>()` return the mathematical integers `W`, `M` and
`M - 1`. The modulus itself never fits in `T`. Each word has a unique
observation `X = to_integer(x)` in `0 <= X < M`. Equality and ordering
agree with the observations. In the other direction, an exact conversion
requires a value in range. A wrapping conversion gives the least
nonnegative residue, including for negative inputs.

| Operation at T | Reading |
| --- | --- |
| `+`, `-`, `*`, unary negation | Reduce modulo M after each operation. |
| `&`, `\|`, `^`, `~` | Operate on W bits. Complement is M − 1 − X. |
| Left and right shift by a word k of the same type | Require 0 ≤ k < W. Left shift multiplies by 2^k modulo M. Right shift divides by 2^k rounding down. |
| `/`, `%` | With Y > 0, quotient and remainder satisfy X = QY + R and 0 ≤ R < Y. Preserve Click's opaque specification result at zero. Program definedness still requires a nonzero divisor. |

A closed literal used at `T` must be in 0 through 255. An unsuffixed
`256` may still be an exact Integer or an argument at a concrete
`uint16` call. The exact expression `x + 1 > x` and the wrapping
`(x + 1 : T) > x` differ at the maximum. The latter needs a premise.
Preserve the distinction in a typed binding, a static query, a package,
an argument and a proof.

### Proof obligations

Check generic declarations even when unused. Check the proof with a rigid
parameter and only the operations and properties supplied by its bound.
At an application, check the substitution and premises and instantiate the
verified statement. Reuse the existing instance identity and the ordinary
concrete operators. A test of each width is a coverage check. Observing
only the instantiations used by a project cannot establish a general law.

- Modular polynomial identities can be proved without computing W. For
  example, `((x + y) - y : T) == x` follows by additive cancellation
  modulo M. Multiplication by two cannot be cancelled. At eight bits,
  zero and 128 have the same double.
- To prove `(x + 1 : T) > x` from `X < M - 1`, show `X + 1 < M`,
  identify the result's observation with the exact sum, then use order.
  This argument only needs the range of X and the symbolic upper bound.
- For `s = (x + y : T)`, the exact sum lies in `[0, 2M - 2]`.
  It has at most one carry. If `X + Y < M`, the observation of s is
  `X + Y >= X`. Otherwise it is `X + Y - M < X`. Thus `s < x` detects
  precisely the carry.
- A bitwise law must hold on all bit positions. A division or shift law
  must name or prove its domain. Preserve the original proof context
  and exact operands of every cited fact. Reject unproved claims even if
  the nearest library declaration has a similar name.
- For a valid count `k`, `(1 << k : T)` is exactly 2^k. The observation
  of `(x << k : T)` is the exact product only when the product fits.
  For example, at eight bits `128 << 1` gives zero. The observation of
  `(x >> k : T)` always equals the quotient by that positive power of two.
  A concrete source language can type its shift count independently.

### Delivery order

1. Close the unsigned ring gap in the width matrix, including the top bit
   and wraparound at 128 bits. Preserve the separate signed policy.
2. Check bounds at declaration and application, including forwarding,
   packaging, explicit and inferred arguments, and literal refusal.
3. Carry the selected arithmetic through generic definitions and calls.
4. Add symbolic bounds, checked modular identities and range reasoning.
5. Use the generic laws in the library and in caller proofs. Retain the
   old entry points and test their existing expansions.
6. Extend the operation matrix and checked laws to bitwise operations,
   shifts, division and remainder. Test each domain boundary and its
   deliberately false twin.
