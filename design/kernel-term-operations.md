# Canonical kernel term operations

## Design check

- **Part** — Fact store, simple tactics and proof construction (fast).
  Explicit proofs need capture avoidance, checked replacement and congruence
  even after expansion removes all search.
- **Fast** — Read the selected root by handle, its immediate slots by
  position, bindings by variable and carrier, and replacements by typed key.
  Memoize by root and relevant scope within one operation. Use the existing
  graph's node handles, application signatures and parent-use index for
  merges. Look up a registered load by its variable. Visit no unrelated
  facts, aliases, memory history or proof states. Charge the selected
  structure, payload work, output and affected index updates.
- **Scaling** — Measure deterministic work at 16, 64 and 256 for shared
  diamonds, nested scopes and affected parents. Separately grow unrelated
  facts, stores and aliases while holding the selected expression fixed.
  Measure registration, merge, transformation and repeated queries separately.
- **Slow** — No new search, proof syntax or expansion steps. Existing
  explicit rewrites must replay without a search helper.
- **Fact stability** — Decomposition and reconstruction read no proof facts.
  The checker validates the selected equality separately. Preserve the
  existing lowering and memory selection rules.
- **Failure** — Distinguish no eligible occurrence, an unsupported payload,
  a type or scope error and exhausted checking work. Never publish a partial
  substitution, use an incomplete key as evidence or report an interrupted
  variable walk as an empty set.

## Goal

A constructor should describe its operands and scopes once. A new ordinary
constructor should then participate in variable collection, substitution,
alpha-equivalence, rewriting and congruence without separate recursive
implementations. Its owner still supplies formation rules and any special
inferences. This extends the [kernel term design](kernel-terms.md) and its
single substitutive equality at each [type](kernel-types.md).

Consider `f(x, if c { 1 } else { 2 })` where `f` returns `Bool` and its
second parameter is `int32`. Replacing `x` must preserve the conditional
exactly. Replacing `c` must rebuild an integer conditional. The result type
of `f` tells us neither the types of its operands nor how to rebuild them.

Today the [Boolean walker](../src/kernel/primitives/kernel_term/boolean.rs)
can descend through call arguments and rebuild an encountered `If` as a
Boolean. Meanwhile [term children](../src/kernel/primitives/kernel_term.rs)
omit inputs stored in several pointer and read payloads. A flat list of
children also leaves every caller to recover the scopes of folds and matches.

## One structural contract

Give each constructor a borrowed description of one layer of the existing
term. Use an exhaustive match on `KernelTermNode` without a default leaf.
Delegate payloads to their owners. Keep the description transient so a
second expression tree cannot diverge from the interned one.

| Component | Responsibility |
| --- | --- |
| Head | Identify the operation, result type and fixed semantic parameters, including declaration, variant, format and observation as applicable. |
| Ordered slots | Expose each logical input with its role, required type and any declarations in scope on that edge. Preserve repeated positions. |
| Reconstruction | Validate changed slots together using the original constructor's formation rules. Preserve fixed parameters and update any dependent producer or evidence consistently. |
| Retained information | Keep written names, source locations and access evidence available for raising and checking. Specify separately what contributes to exact storage identity and semantic keys. |

For example, a fold exposes start, end and initial value in the outer scope.
Only the body introduces the accumulator and item. A match exposes its
scrutinee in the outer scope and each arm body under that arm's declarations.
Declarations participate in scope and renaming. They are never replaceable
value occurrences. Proposition quantifiers use the same scope machinery
around their bodies. Specification syntax, resources, sequences and
execution states keep their own outer structure and delegate selected
embedded terms to these operations.

Provide three ways to consume the description.

1. **Visit** in slot order, with early exit. Distinguish occurrence queries
   from queries about distinct nodes. A repeated argument has two positions
   even if both hold the same handle.
2. **Transform** by testing for a replacement before descending. Reuse the
   original handle when unchanged. Rebuild only changed ancestors, preserving
   every untouched slot and the declared result type. No implicit reduction,
   branch choice or algebraic simplification belongs in reconstruction.
3. **Fold** child results into a shallow key or summary. Include the head,
   slot order and binding structure. Let the consumer choose the child keys.
   A fingerprint accelerates lookup. Compare the full shallow key on collision.

Use an explicit worklist with enter and finish frames. Share the scheduling
code across consumers. Cache completed results for the same root, effective
scope and operation context only. A selected occurrence can depend on its
path. Never reuse its replacement at every occurrence of a shared node.
Use compact scope handles and share unchanged environments. Avoid copying a
whole binder stack into each key or expanding a shared DAG into a tree.
Count actual traversed edges and distinct scoped visits, including adapter
work. Keep the existing checking budgets and deterministic charges.

## Binding and equality

Resolve each occurrence against the nearest declaration in its binding
carrier. Preserve the distinction between program, mathematical integer
and algebraic names that share a numeric identifier. A change of machine
observation alone cannot change the binder.

Keep original identities and spellings for storage and raising. For alpha
keys encode bound occurrences by relative binder position and typed slot,
and free occurrences by their free identities. Thus `forall x. f(x, y)`
and `forall z. f(z, y)` have the same key. Binding `y` instead changes it.
Under simultaneous substitution, look up each free occurrence in the
original map once. Freshen a conflicting declaration before descending.
Substituting `x ↦ y` into `forall y. P(x, y)` must yield the equivalent of
`forall z. P(y, z)`. Never recursively apply the same map to its replacements.

For a checked equality `a == b`, substitution in a well-typed predicate
must preserve truth. Explicit rewriting selects an eligible occurrence and
direction using the proof step's rules. Congruence maintains the consequence
incrementally. Both must agree on the constructor and the role of each slot.

| Consumer | What identifies a child |
| --- | --- |
| Exact interning | Original typed child identity and required exact payload |
| Alpha key | Scoped structural key with bound positions |
| Graph application | Current class of a free value, or a scoped template with typed bound positions and free captures |

Keep [scoped templates](../src/kernel/equality_graph/terms/congruence/scopes.rs)
separate from program values. Merging a free capture updates its indexed
parents. A fact about a free variable must never rewrite a shadowed use.
Graph representatives are local and mutable, so they cannot appear in
persistent term identities. A shared description licenses congruence only
for the declared semantic inputs. It grants no injectivity or new union rule.

## Boundaries to preserve

| Family | Contract |
| --- | --- |
| Calls, constructors and generic datatypes | Retain the resolved declaration, instantiated types, ordered arguments and declared result across every result sort. Keep captured applications consistent with rewritten slots. |
| Numeric operations and conditions | Preserve arbitrary-precision integer semantics, machine widths, cast spelling where required, and the distinction between logical Bool and its stored representation. Keep float identity distinct from IEEE comparison, including signed zeros and NaNs. |
| Pointers, slices and arrays | Expose logical inputs such as origin, displacement, bounds and count according to the producer. Preserve the access domain and required evidence. Equal numerical addresses permit substitution of address observations alone. |
| Reads and registered loads | Expose selected address operands and retain kind and program point. Preserve the existing version-point rule for graph identity. Revalidate dependent information when rebuilding. Never walk a memory state or resolve an alias as part of a structural visit. |
| Native and imported payloads | Classify each as atomic, decomposable through a checked adapter, or opaque for a particular operation. A hidden capture requires an exact environment for conservative comparison. Refuse unsafe replacement. Never infer closure from the absence of exposed children. |

For example, a read represented as a slot and one represented as a
descriptor can share a [read view](../src/kernel/primitives/kernel_term/reads.rs).
The adapter retains enough information to reconstruct each form. An
unchanged sibling can be reused without exporting it. When an operation
must inspect that sibling, it needs a complete view or a sound refusal.

## Migration in seven stages

Move one family at a time. Compare old and new behavior in tests, using
independently constructed expected terms for known discrepancies. Remove
the superseded path when its replacement passes. Keep a single production
answer throughout migration.

### 1. Structural contract and regression cases

Inventory every node and payload against the contract above. Record slot
order, scopes, retained evidence, reconstruction owner and any unsupported
operation. Start with the [congruence tests](../src/kernel/equality_graph/terms/congruence/substitution_tests.rs)
and add a shared matrix for the following experiment.

- Choose the replaced argument and the call result independently from
  `int32`, `Integer` and `Bool`.
- Test a unary call, then insert a literal word, conditional word, pointer
  or conditional pointer before or after the selected argument.
- For each of the 81 cases, construct the expected call independently.
  Assume the original predicate and check the target before and after adding
  the equality. Separately request the explicit rewrite with that premise.
  Close and reopen a variable, checking the fresh occurrence and a free
  variable control.

An exploratory run on `ad747fe90e` found 81 graph successes and 56 exact
rewrites. All 18 conditional-pointer sibling cases failed explicit rewriting.
Reproduce the discrepancies in repository tests. Pair the Boolean conditional
panic and missed binder renamings with focused fixes as soon as isolated.
Keep the development gate green without blessing incorrect behavior.

**Exit** — Every variant has an explicit classification. The matrix can
distinguish graph inference, rewrite output and binder behavior. Surface
regressions cover a unary Boolean predicate and a quantified call with an
integer conditional.

### 2. Canonical traversal

Implement borrowed slots and iterative visiting. Migrate free-variable,
capture and dependency collection, beginning with mixed calls. Keep
occurrence ordering where clients require it. Reuse the pattern of the
[specification walker](../src/kernel/spec/walk.rs) for exhaustive dispatch.

**Exit** — Test repeated slots, deep terms, a shared child both inside and
outside a binder, hidden address inputs and opaque memory states. Distinct
visits scale with the selected DAG and relevant scopes.

### 3. Checked reconstruction

Implement identity-preserving transformation. Start with calls and typed
conditionals, then constructors, arithmetic, observations, reads and pointer
producers. Replace sort-specific reconstruction in general walkers.

**Exit** — For each family test a no-op, a change at every legal position,
and rejection of invalid types or evidence. Check exact sibling identity,
producer consistency and unchanged sharing. Changing a guard preserves the
branch type across all supported result sorts.

### 4. Binding and simultaneous substitution

Share scope entry, lookup, freshening and exit across folds, matches and
[quantifiers](../src/kernel/quantifiers.rs). Migrate typed renaming and
substitution. Keep the existing batched closing of consecutive binders.
Outer state operations still decide which evidence fields may change.

**Exit** — Opening after closing agrees with fresh substitution. Test swaps,
shadowing, nested capture, identical numeric names in different carriers,
separate match arms and interrupted walks. No partial result escapes.

### 5. Structural keys and alpha-equivalence

Derive [fact keys](../src/kernel/proof/fact_keys.rs) from scoped folds.
Share binder resolution with graph templates. Start with mixed arguments
that currently require native export. Retain operation-specific restrictions
on admissible loads and exact inputs.

**Exit** — Renaming a binder preserves its key. Changing a free capture,
binder sort, argument order or read domain remains distinguishable. Test
collision handling and identical roots reached in different environments.

### 6. Rewriting and congruence

Move [checked rewriting](../src/kernel/proof/equality_rewrite.rs) onto the
transformer. Feed the same semantic slots to graph registration, retaining
the existing application and parent-use indexes. Keep explicit reductions,
memory bridges and arithmetic inference in their respective owners.

**Exit** — All 81 cases yield the expected rewrite and graph consequence.
Check both premise orders and missing-premise controls. Extend coverage to
datatypes, floats, scoped bodies, reads and pointer observations. Reject
substitution of a whole pointer from address equality and of a wide value
from a narrow observation. Replay explicit Surface proofs without search.

### 7. Retirement and enforcement

Delete duplicate structural walks and compatibility exports used solely to
inspect terms. Document remaining adapters and their owners. Make new
variants require an explicit structural decision. Keep per-operation tests
that detect even nested exports. Use the [conversion census](../docs/internals/testing.md#counting-native-carrier-conversions)
to identify remaining callers. Boundary conversions and cache fills make a
global count of zero an unsuitable target.

**Exit** — Ordinary constructors inherit all general operations from their
description. Run the kernel scaling tests and the full development gate
(`scripts/check.sh`) on an 8 GB machine with swap disabled. Record peak
memory and elapsed time against the same upstream configuration. Verify
that no general walker exports a term to rediscover its logical structure.
