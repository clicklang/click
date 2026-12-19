# Canonical kernel term operations

The kernel shares a borrowed description of typed operands and lexical
scopes across traversal, rewriting, fact keys and graph registration. The
[implementation table](#implementation-and-ownership) records the remaining
payload owners. The [migration plan](#migration-in-seven-stages) describes
the obligations each family had to meet.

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

Before the migration, the [Boolean walker](../src/kernel/primitives/kernel_term/boolean.rs)
could descend through call arguments and rebuild an encountered `If` as a
Boolean. A [flat list of children](../src/kernel/primitives/kernel_term.rs)
also omitted inputs stored in pointer and read payloads and left each
caller to recover the scopes of folds and matches.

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

## Implementation and ownership

[One layer](../src/kernel/primitives/kernel_term/structure.rs) borrows a
`KernelTermNode`. The exhaustive match is the inventory. A slot's index is
its position in the operator below. Its original type witnesses the type
accepted at formation. A rebuild checks arity and all slot types, and returns
the original handle when the slots are unchanged. The result type, declaration
and other fixed parameters come from the original term. In particular,
reconstruction of an `If` never chooses a branch.

| Family | Ordered inputs and scope | Owner of retained information |
| --- | --- | --- |
| Variables, literals, thread handles | None | The original atom retains the typed name, literal or handle. |
| Pure, machine-word, algebraic and floating calls | Arguments in declaration order, including repeated arguments | [Calls](../src/kernel/primitives/kernel_term/call.rs) retain declared results separately from machine observations. The supplied application owns its selected machine slots and exact descriptors. Algebraic and float calls keep their per-position carriers. |
| Choice, comparisons and logical equality | Guard, true arm, false arm for choice. Ordered operands for relations | The head retains the relation, width, signedness or float format. Logical truth, a stored byte, float identity and IEEE comparison retain separate readings. |
| Integer, word and floating arithmetic, casts, observations | Source operand or ordered operands | The operation retains its operator, cast spelling, source and destination. Arithmetic owners perform explicit reductions. |
| Constructor and program parameter | Fields in variant order or one algebraic operand | [Constructors](../src/kernel/primitives/kernel_term/algebraic.rs) retain the datatype and variant. The parameter wrapper retains its program type. |
| Match | Scrutinee, then one body per arm | [Arms](../src/kernel/primitives/kernel_term/matches.rs) retain variant, binding types and written names. Only the corresponding body sees an arm's declarations. |
| Fold | Start, end, seed, body | [Folds](../src/kernel/primitives/kernel_term/folds.rs) retain the index type. Only the body binds the accumulator and item. |
| Pointer, slice, callback, pointer call, arithmetic and read | The complete value exposes address, provenance, array owner, bounds and count as applicable. A producer can also retain a call, the two arithmetic operands and stride, or a selected cell. | [Pointers](../src/kernel/primitives/kernel_term/pointers.rs) own qualifiers and access evidence. A bare operand change cannot certify a new pointer. Evidence can refine the same address. A moved value needs its new producer or the complete replacement value. |
| Array reference, observed pointer | Pointer or original argument | The element type and point belong to the reference. Rebuild an observation from its complete source. Null references have no read point. |
| Address, offset and whole-pointer predicates | Ordered address, offset or pointer inputs, according to the observation | [Address templates](../src/kernel/equality_graph/terms/congruence/scopes/addresses.rs) distinguish address roles and typed displacements. Only a whole-value equality carries the complete pointer domain. |
| Integer, algebraic and float reads | Selected address, with a point and decoding | [Reads](../src/kernel/primitives/kernel_term/reads.rs) distinguish owned slots from descriptors. Only the read owner may select a replacement cell. Registered loads use their indexed definitions. |
| Written or imported words, stored arguments, machine observation inputs and application counts | The selected producer, descriptor or complete application, according to its owner | A consumer must handle the named payload, request its exact identity or decline. An empty child slice grants no claim about free names or memory. |

The [scheduler](../src/kernel/primitives/kernel_term/structure/walk.rs)
requests one edge at a time. A visitor can stop before the next operand.
A scoped fold memoizes completed values by term and local frame. An
intrinsic summary can instead remove bound names at the parent. Readers
of free variables, fresh names and Integer observations can supply one
table for related roots in the same query. The walker stores a completed
answer once in that table. An interrupted parent remains absent. A
[scaling test](../src/scaling_tests/kernel/primitives/kernel_term.rs)
counts copies and visits before and after interruption. Occurrence queries
retain repeated positions. Consumers of opaque inputs select the payload
before descent. Checked work exhaustion unwinds open scopes and
propagates to the caller. A failed walk cannot supply a partial key or
replacement.

[Name maps](../src/kernel/primitives/kernel_term/structure/bindings.rs)
record changes by carrier and restore shadowed names in reverse order.
[Quantifiers](../src/kernel/quantifiers.rs) close a prefix in one
simultaneous substitution. A guard sees only its own prefix. Pointer binders
use the existing paired pointer and count renaming. The
[typed transformer](../src/kernel/proof/term_rewrite/operands.rs)
treats replacements as terminal. Fold and match owners freshen conflicting
declarations before selecting their bodies. Picking a fresh name must
reserve every name in the input, including local declarations. Testing
whether the source of a rewrite would be shadowed needs only its free
occurrences in the corresponding carrier. A field bound inside a match
therefore cannot block an unrelated substitution outside that arm.

An [explicit Boolean rewrite](../src/kernel/proof/equality_rewrite.rs)
requires an actual occurrence. A change in the storage of a call argument
cannot count as a replacement. An earlier rewrite may have selected a
branch, as in the [tree membership proof](../examples/modeled-binary-tree/modeled_binary_tree.click).
If the source is absent as written, the checker can select branches in
that source using a Boolean literal or equality between two Boolean
literals. For example, `if false == true { t } else { e }` denotes `e`.
The target stays as written and the original equality controls capture.
This step never consults other facts, guesses an unknown guard or retries
after a refusal.

[Integer rewriting](../src/kernel/proof/term_rewrite/retained_integer.rs)
uses the same scheduler for both a stored field and a native API request.
An exact substitution can match an observation through its existing
rule W value reading. Only the guard owner can select an arm and skip the
other one. The memo key includes the active scope, shadowing, load policy,
match reduction and the requested reading. A restricted arithmetic query
cannot acquire new inputs by hitting the cache of a more general rewrite.

For example, `score(x, if c { p } else { q }) + 1` has an Integer result.
Even when `p` and `q` are ordinary pointers, the call has no single
pointer to put in a written argument. Rewriting `x` keeps the choice and
both of its branches. This also works when the sum is converted to a
machine integer. An API that promises a native result can decline a value
outside its range. Computing the [Integer identity](../src/kernel/primitives/integer.rs)
of a match uses the stored scrutinee and declaration keys, with each
arm body identified by its shared Integer handle.

A captured call exposes a borrowed argument at each position. The
[application owner](../src/kernel/primitives/integer.rs) checks all
replacements before publishing a new call. An unchanged argument keeps its
original producer, including the selected read point. A complete pointer
word retains its numeric operand, pointer and tag together. A numeric
observation can use just the operand. [Contract certification](../src/kernel/api/contract_certification/retained_syntax.rs)
checks the written admission rules even when two producers share an ID.
A stored float needs no native argument to make this check.

[Storage keys](../src/kernel/execution_value/storage_keys.rs) evaluate the
logical inputs of a condition in postorder. Boolean calls use the same
cached application identity as other typed calls. Each arm of a pointer
choice supplies its complete pointer key, including bounds and count.
None of these queries requires a native copy of the enclosing call.

[Fact keys](../src/kernel/proof/fact_keys/typed.rs) combine scoped child
identities. The [interner](../src/kernel/proof/fact_keys/canonical.rs)
compares the complete shallow node on a fingerprint hit. Machine arguments
share one scalar node table, including the two occurrences of a repeated
producer. Separate load and comparison policies cannot reuse one another's
cached keys. [Graph templates](../src/kernel/equality_graph/terms/congruence/scopes.rs)
resolve the same declarations but keep graph classes local. Free captures
remain indexed uses, so a union reconsiders just its affected parents.

A datatype equation can also appear as a Boolean condition. Both forms
use the same typed sides for substitution and graph lookup. The
[constructor fact index](../src/kernel/proof/facts.rs) stores the complete
datatype key. It can select a nested argument even when its parent has no
native spelling. A graph lookup keeps its constructor witness as a stored
term. Rules that project native fields select a constructor first and
check its fields against the resolved schema. Resource fields use the
same substitution on stored datatype and Integer roots.

[Built-in equality](../src/kernel/reasoning/path_facts.rs) checks the
result type and the exact arguments of a datatype call. For example,
`wrap(select(if c { p } else { q }))` equals itself without choosing a
pointer. Changing `q` alone establishes neither equality nor disequality.
The [argument check](../src/kernel/primitives/kernel_term/algebraic_call.rs)
visits nested calls by producer. An imported constructor with a missing
field still fails its schema check, even on both sides of the same equation.

[Address discovery](../src/kernel/equality_graph.rs) visits the unconditional
arguments of a selected application. For `f(p, if c { q } else { r })`,
it can register `p`. Neither `q` nor `r` alone is a premise. Congruence
still retains both branches and the guard. Likewise a change to an
address can move a [selected read](../src/kernel/proof/equality_rewrite/pointer_reads.rs)
without establishing equality of its enclosing pointers.

The [variable readers](../src/kernel/reasoning/variable_collection/retained_folds.rs),
[resource diagnostics](../src/kernel/resource_tracker/mod.rs) and
[rewrite projections](../src/kernel/proof/equality_rewrite/shared.rs)
choose which inputs contribute to each question. For example, a diagnostic
can treat a pure call as opaque while a capture check must inspect its
arguments. [Execution substitution](../src/kernel/reasoning/substitution.rs)
shares the datatype traversal for pointer and bitvector variables. It
retains the distinction between an entry read and a selected scalar cell.
The graph reads the arithmetic producer of an imported machine observation
from Integer identity. No structural operation searches previous states
for a value.

### Native output

[Descriptor outputs](../src/kernel/primitives/descriptor_values.rs) still
serve callers that need a native value, including execution interfaces,
proof output and Surface raising. A [selected constructor projection](../src/kernel/proof/term_rewrite/retained_matches.rs)
can request a checked native field for a binding that requires that form.
The stored program value's protocol hash and debug output keep the native
spelling when one exists. A pointer choice has no single native address.
It hashes the complete storage key and prints the typed root. An Integer
or datatype field that cannot be printed natively also keeps its root
available for diagnostics.

The [conversion census](../docs/internals/testing.md#counting-native-carrier-conversions)
counts the first request that fills a lazy output. It records the outermost
conversion at its caller. Tests of a single operation also count nested
conversions and check individual argument caches before and after a rewrite.
The two measurements answer different questions. The corpus can locate a
busy compatibility path. Only a test that starts with cold inputs can show
that an operation needs no such path.

## Verification

The [matrix](../src/kernel/proof/term_operations_tests.rs) passes all 81
cases for congruence in both premise orders, explicit rewriting, closing
and reopening, and alpha-equivalence with free-variable controls. The
[Surface fixture](../mdtests/typed_call_operations.md) replays three
proofs with search disabled. [Scaling tests](../src/scaling_tests/kernel/proof/term_operations_tests.rs)
measure shared terms and guarded prefixes at sizes 16, 64 and 256.

The development gate passed with this implementation on upstream
`2860705910` and on that upstream revision alone. The two pairs of runs
were consecutive, with the implementation first. Both checkouts ran
`scripts/check.sh --no-fail-fast` with the standard low-memory settings,
four CPUs, an 8,000,000,000-byte cgroup limit and swap disabled. The
toolchains, pinned frontends and downloaded dependencies were ready. Each
cold run started with an empty Cargo target directory. Each warm run
reused that build without edits.

| Measurement | Upstream | With shared operations |
| --- | ---: | ---: |
| Cold gate | 36m 20.5s | 38m 02.2s |
| Cold compilation, both Cargo steps | 24m 46s | 25m 44s |
| Warm gate | 11m 36.7s | 10m 10.0s |
| Largest compiler resident high-water mark | 7.151 GB | 7.181 GB |
| Cold peak anonymous plus kernel memory | 7.103 GB | 7.172 GB |
| Warm peak anonymous plus kernel memory | 2.897 GB | 2.874 GB |
| Library tests plus fixture suites passed per run | 10,564 + 5 | 10,624 + 5 |

The compiler peak was the kernel test binary in both builds. Samples
every 500 ms read each compiler's `VmHWM` and the cgroup's `memory.stat`.
These measures overlap. The cgroup peak including reclaimable file cache
reached the cap on both cold runs. All four runs recorded zero swap and
zero out-of-memory events. The branch included one more Markdown fixture
and 60 more library tests.

All four runs exceeded the ten-minute gate budget. An earlier run of the
same upstream checkout took 23m 39.6s cold and 7m 30.5s warm with a peak
compiler RSS of 7.156 GB. The measurements establish feasibility on this
machine. Timing varied too much to infer a change in gate speed.

On the same revision, both four-worker `scripts/omt-census.sh` runs
passed 25 harness tests. They recorded 122,453 outermost conversions on
upstream and 78,072 with these changes. Argument exports fell from 28,811
to 911. The largest remaining site was debug formatting of stored program
values (29,336). Cache accounting and caller attribution also changed.
These counts locate conversions. They do not measure elapsed time or show
whether a particular walker needs a native output.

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
