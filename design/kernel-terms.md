# Canonical kernel term design

The kernel uses one substitutive equality at each [type](kernel-types.md).
If `a == b` in a proof context, every well-typed predicate on those values
must respect that equality. When a fact says two values agree in only one
respect, equate the observations that express precisely that agreement.

The [migration record](#migration-in-seven-stages) describes the seven
stages and the boundaries that remain. The [rule table](#implementation-boundaries)
maps each class of graph updates to its evidence.

## Design check

- **Part** — Frontends, Symbolic execution, Fact store, Condition decision,
  Memory and Proof construction (fast).
- **Why here** — Even a fully expanded proof needs to form typed terms and
  substitute equals. No search is needed to recognize a congruent application.
- **Fast** — Look up declarations by resolved identity, terms by immediate
  keys, classes by local handles and applications by head and child roots.
  Index affected uses by child class and argument position. Maintain those
  indexes on changes and read the root on a query. Select a read by version
  point, kind and operand identities. Never enumerate a class to choose a
  spelling, scan history for an equal read or materialize all projections.
  Charge maintenance to changed entries and new consequences. Deterministic
  work tests vary expression depth, affected uses and intervening stores
  at 16, 64 and 256. They measure registration, merge and repeated queries
  separately and grow unrelated classes and memory history independently.
- **Slow** — No change to search, budgets or expansion. Keep existing
  arithmetic and memory proof steps available in explicit proofs.
- **Fact-stable** — Formation uses no equality facts. Evaluation may select
  a state and resources. Facts can refuse an operation, discharge an
  obligation or add a side fact. Learning an alias never changes the term
  lowered from an expression.
- **Failure** — Reject ill-typed input at formation with the expected and
  actual types. Leave an unsupported equality undecided. Preserve the
  specific failed access or definedness obligation.

## Implementation boundaries

The [input log](../src/kernel/equality_graph/inputs.rs) retains checked
premises for restriction and replay. The [union worklist](../src/kernel/equality_graph/terms/unions.rs)
labels each local consequence at its producer. A test-only sort index
tracks the result and remaining arity of each graph node. Before every
union it checks both endpoints and the rule's permitted domain. The
index is local to the same persistent branch as the nodes. This catches
sort errors. Each semantic justification still belongs to its producer.

| Producer | Evidence and permitted conclusion |
| --- | --- |
| Checked premises | Equality of the selected offsets, structured addresses, complete pointers, provenance, mathematical integers, same-width words or same-datatype values. A stated float identity joins the representations. A true logical Boolean equality joins its Boolean operands. |
| Address definitions | Affine normalization, named displacements and definitions of typed pointer reads stay within the structured address or exact offset domain. Projecting a numeric address gives a 64-bit equation. Cancellation needs the same block. A product used as an exact displacement needs a non-wrapping witness. |
| Application signatures | Same head applied to the same argument classes. This is the only rule allowed to merge partial applications. |
| Datatypes | The same constructor in one class gives equal fields. Different variants give a contradiction. A known constructor lets a match reduce to its selected arm with scoped bindings. |
| Pointer components | Equality of complete values transports provenance, bounds and any wide count. A checked read bridge links the corresponding read domains. Numerical address equality alone licenses neither inference. |
| Machine and Integer rules | Constant evaluation, units, modular projection, round trips and the guarded conversion laws in [machine relations](../src/kernel/equality_graph/terms/machine_relations.rs). A Boolean cast retains its zero and one equations. |
| Read transport | Same-kind versioned read congruence, signed and unsigned conversion at an identified cell, or an explicit unchanged source for the selected byte range. |

## The contract

Fix a proof context Γ, including its binder scope and path assumptions.
For a predicate P over T the kernel supports the following inference.

```text
Γ ⊢ a : T      Γ ⊢ b : T      Γ ⊢ a == b      Γ ⊢ P(a)
────────────────────────────────────────────────────────
                       Γ ⊢ P(b)
```

For a pure function f this gives `f(a) == f(b)`. Substitution is
capture-avoiding. Keep other inputs fixed, including any memory version.
Model a state-dependent expression by making its dependencies explicit.
Partial operations retain their domain obligations. Equal arguments give
equal domain predicates and equal results where defined. Evaluating an
effectful program expression twice can produce two distinct events.

**Canonical** means each logical operation has one typed description of
its meaning and inputs. We need no universal normal form for all provably
equal expressions. Keep three implementation questions separate.

| Question | Evidence | Lifetime |
| --- | --- | --- |
| What did the author write? | Retained producer, names, source types and program points | Through diagnostics and proof expansion |
| Is this the same constructed term? | Exact typed key over the head, payload and immediate child identities | Within the owning term store |
| What values have we proved equal? | Membership in one typed e-class | Within the current proof context |

Identical terms are reflexively equal. Different term IDs say nothing about
disequality. A hash hit needs exact key agreement. A representative can
change after a union and cannot serve as a persistent term ID, a spelling
for replay or evidence in a sibling branch.

### Choosing what to equate

Suppose two pointers have the same numerical address and only one designates
a readable object. Merging the pointers would transport readability by the
rule above. Merging `address(p)` and `address(q)` lets every function of
the address use that fact and leaves the complete pointers distinct.

Use an observation when the relationship means agreement on a particular
quantity. The following notation describes internal semantics. It proposes
no new Surface syntax.

| Known fact | Equation to admit | What still needs evidence |
| --- | --- | --- |
| Complete pointer equality | `p == q` | Ownership of the referenced object |
| Non-null C pointer comparison succeeds | `address(p) == address(q)` | Equal allocation origin, bounds or full pointers |
| Two execution words carry the same number | `bits(x) == bits(y)` | Preservation of a pointer record |
| Integers agree modulo 2ⁿ | `low_n(i) == low_n(j)` | Equality in the mathematical integers |
| A checked frame preserves a read | `read_k(v,a) == read_k(w,a)` | Equality of other reads or whole memory states |
| IEEE comparison succeeds | `ieee_equal(x,y) == true` | Equality of float representations |

IEEE comparison is a predicate. NaN fails self-comparison and opposite
signed zeros compare equal. No total projection followed by logical
equality can implement a nonreflexive relation. Keep order, separation,
permissions and definedness as predicates or proof judgments as appropriate.

Congruence runs from inputs to outputs. Every reverse inference needs its
own law, such as injectivity of a particular datatype constructor. Even
agreement on every currently registered projection is insufficient to
merge two values. Extensionality requires a specified complete set of
components and compatible types.

## Migration in seven stages

### 1. Equality and congruence audit

Every entry in `PendingUnions` carries a `MergeRule`, including unions
discovered while closing a different rule. The declaration of the rule,
the matrix of permitted sorts and a deliberately ill-sorted test live in
[unions.rs](../src/kernel/equality_graph/terms/unions.rs). The [closure
loop](../src/kernel/equality_graph/terms.rs) uses the distinction between
a definition and a learned alias to maintain completeness of the affine
address index.

At `7dd04760a7` a probe of ten 32- and 64-bit binary operators in both
operand positions and both registration orders missed four of 80 queries.
The opaque count in `x << a` and `x >> a` hid equality of unsigned 64-bit
counts. The [regression matrix](../src/kernel/equality_graph/ordinary_expression_tests.rs)
now varies the count's own width. For example, knowing two counts have
equal low words leaves their wider classes distinct. Each case keeps a
sibling context in which the premise was never admitted.

### 2. Canonical term vocabulary

[KernelTerm](../src/kernel/primitives/kernel_term.rs) owns the exact typed
producer. `KernelTermNode::operands` lists immediate expression children in
order, including guarded arms, pointer producers and array inputs. Native
addresses and checked read descriptors have specialized views. The
[call constructor](../src/kernel/primitives/kernel_term/call.rs) checks the
arity and parameter types against a resolved, monomorphized
[signature](../src/kernel/types/function.rs). A change of observation
preserves the callee's declared result.

[Application registration](../src/kernel/equality_graph/terms/congruence.rs)
uses one function head with result sort, resolved name and arity. Parameter
tags retain the domain in which each argument was supplied. An array
reference keeps its element type and read point. A constructor carries its
datatype and variant. Conditional applications put their guard first,
then the two arms. Captured applications, roots and written word slots
supply inputs to the same worklist.

For example, take a fresh function `f` with a pointer parameter. The
term `f(if c { p } else { q })` has one argument even when neither branch
has been selected. The argument key retains the guard and both typed
producers. Knowing `p == r` justifies replacing `p` by `r` in this call.
The guard remains undecided. A reader that requires one live pointer
still needs a selection. The graph admits Boolean call facts through the
same operand reader used on replay. The [Integer view](../src/kernel/primitives/integer_node.rs)
borrows the callee and its typed arguments. A compatibility reader can
request a written application when every slot has a native descriptor.
If that conversion fails, the graph still has the complete application.
Dependency collectors can visit the guard and both branches. Splitting
those dependencies never changes the call’s arity or identity.

The [rewrite matcher](../src/kernel/proof/machine_source_match.rs) compares
two direct machine calls by observation type, declared result and exact
application identity. It uses the same key when a call is nested in an
expression. A call declared at `int32` can also be read at `uint32`.
That reading keeps its original declaration. For a direct call and an
arithmetic expression the heads alone settle the comparison. Written
slots and observation wrappers can hide a call, so the matcher opens
those representations before deciding.

### 3. Machine values and observations

`Bits(width, atom)` represents a machine input at one of 8, 16, 32, 64
or 128 bits. The [machine registrar](../src/kernel/equality_graph/terms/shared_machine.rs)
reads a shift count at the count's format. Bit operations whose results are
independent of signedness share a head. Division, remainder, arithmetic
versus logical right shift, ordering and overflow retain the interpretation
they require. A signed interpretation of `0xff` at eight bits gives −1.
The unsigned interpretation gives 255.

The [conversion rules](../src/kernel/equality_graph/terms/machine_relations.rs)
relate observations, extensions, truncations, representations and round
trips only under their own hypotheses. Validation of shift counts and
[arithmetic domains](machine-integers.md) stays with execution. The
[float registrar](../src/kernel/equality_graph/terms/congruence/floats.rs)
distinguishes representation identity, IEEE comparison and classification.
Only true identity permits a value merge. Tests include both zeros and NaN.

### 4. Pointer values and observations

The complete pointer constructor takes origin, selected bounds, numerical
address and, for a wide pointer, element count. The enclosing type records
the pointee. A stated full-value equation and one obtained through
[constructor injectivity](../src/kernel/equality_graph/algebraic_tests.rs)
use the same field rule. A [pointer-valued call](../src/kernel/equality_graph/pointer_call_tests.rs)
has a single application identity. Its address, provenance, bounds and
count are separate projections. A dependency queue connects nested calls
to their arguments without recursively opening the whole chain.

Structured block-relative addresses, exact offsets and wrapping words
have different domains. A comparison of [unresolved pointer choices](../src/kernel/spec/conditional_tests.rs)
retains the guard, both typed alternatives and the null-comparison rule.
It transports the truth of the predicate. Choosing an arm still needs a
guard decision. A comparison with null tests the address.

For [pointer-carrying integers](pointer-integer-representations.md), a
numeric equality transfers only the number. Recovering a pointer record
needs evidence about the complete execution value. The fixtures exercise
[full equality](../mdtests/a_value_equality_can_transfer_pointer_provenance.md),
[one-past rejection](../mdtests/address_equality_does_not_grant_access_to_a_one_past_pointer.md),
[numeric word rejection](../mdtests/a_numeric_pointer_integer_fact_does_not_grant_bounds.md)
and [explicit transport](../mdtests/saved_word_explicit_transport.md).

### 5. Memory observations

[Reads](../src/kernel/equality_graph/terms/reads.rs) apply a head containing
a selected version and decoding to the class of the cell. Scalar, float,
algebraic, loaded pointer address, provenance and bounds observations keep
their distinct result domains. A registered scalar name can acquire this
application when its definition becomes available. The head uses the
producer's read key. The original program point stays available to raising.

Equal numerical cells suffice for numeric observations within one version.
Pointer metadata uses the structured source cell. Cross-version transport
requires a checked source for the particular range. A slice count depends
on the whole 16-byte record. The [load rules](loads.md) keep volatile
events, access rights and overlapping writes separate from congruence.
[Different reads at one address](../mdtests/a_byte_read_is_not_the_int32_read_at_its_address.md)
remain separate even on the same path.

### 6. Uniform congruence and substitution

Each [application](../src/kernel/equality_graph/terms.rs) describes its
operands once. Registration indexes those operands. Reindexing uses the
same description with current child roots. A symmetric equality sorts
the two roots only in its lookup key. Exact inputs retain their written
order. A union updates affected parents until closure. A late application
consults the same signature table. Persistent indexes isolate siblings.

[Scoped registration](../src/kernel/equality_graph/terms/congruence/scopes.rs)
abstracts a body over typed lexical positions. Its maximal free subterms
refer to ordinary value classes. Template classes are distinct from
values, so an equation about a free variable cannot reach its shadowed
occurrence. A fold binds only in its body. A match binds each arm
independently, including floating-point arms. Program, Integer and
datatype variables have separate namespaces. A change of signedness
preserves the program binding and changes the observation. A symbolic
slice binds its element count with its address. A callback has its own
function address. A generic program parameter uses the underlying
algebraic binding.

A [pointer in a body](../src/kernel/equality_graph/terms/congruence/scopes/addresses.rs)
can depend on a local name through its subobject width as well as its
displacement. For example, when the width is the fold index `i`, renaming
that index to `j` preserves the body. An equation `i == 4` in the enclosing
context says nothing about that local width. If the width instead uses
a free `n`, an equation `n == 4` applies normally. The same distinction
matters when the pointer is an argument of a slice-producing call and
the body uses only the call's count.

A read with a bound base or index retains the version, decoding, base,
scale and interpretation of its byte displacement. A four-byte scalar
access needs the same width evidence here as in the ordinary read index.
The traversal memoizes shared nodes by expression and lexical scope.

[Constructor selection](../src/kernel/equality_graph/terms/constructor_matches.rs)
has a separate index. Learning a scrutinee alias without a constructor
does no arm-selection work. The address index follows dependencies only
from registered addresses. Quantifiers are propositions. The
[scoped rewriter](../src/kernel/proof/term_rewrite.rs) handles substitutions
under them, and [fact lookup](../src/kernel/proof/facts.rs) retains the
original alpha-equivalent source for replay. The
[fold and match example](../mdtests/closed_equalities_under_binders.md)
requires neither a known iteration count nor a constructor witness.
It runs with proof search disabled. Before this migration, the implicit
closer could prove it by inserting a rewrite, but the direct checker
could not close the equality.

### 7. Retirement of redundant representations

The ordinary application key and its root signature now use the same
`Application` variants. Separate per-result call heads, the opaque shift
count, parallel pointer component propagation and per-family read heads
have been retired. The following boundaries remain intentional.

| Representation | Why it remains |
| --- | --- |
| Retained producer, exact storage key and written point | Diagnostics, substitution and expansion need the original spelling, names, access metadata and program point. |
| Per-graph memo from producer to node | Reuse a shared input at its observation width. A node id outlives a change of representative only in its own graph. |
| Literal, variable, thread handle, allocation origin and native scalar input | These name atomic data in their domain. A registered load name gets an application when its definition is known. |
| Deferred pointer function identity | Break recursive registration of nested pointer producers. The worklist supplies its defining application once. |
| Word observed outside its producer width | Retain the exact endpoint when there is no typed conversion law. Equating a narrow observation never justifies agreement of the missing high bits. |
| Exact foreign float input or guard | Where a retained input has no checked decomposition, only its exact identity can match. No equality of guessed children is admitted. |
| Scope-sensitive native payload | Reuse the proof rewriter's carrier walk to capture free inputs. If a descriptor hides a bound name without a typed child view, include the exact environment in the key. This can miss an alpha-renaming and cannot turn a local occurrence into a free one. |
| Input log, proof sources, constructor witnesses, indexed arithmetic and memory rules | These retain evidence or implement a specific inference with additional hypotheses. Class membership cannot reconstruct that evidence. |

The [kernel matrix](../src/kernel/equality_graph/terms/congruence/substitution_tests.rs)
changes one argument at a time across mathematical integers, machine
integers, datatypes, Booleans and floats. The
[Surface test](../src/surface/proof/pure_theorems.rs) supplies a fresh
uninterpreted declaration through the test environment. It changes
each argument independently, replays the printed certificate with
proof search disabled, and checks that the converse fails. No rule
refers to that declaration by name.

## Validation across stages

Keep positive proofs alongside negative cases that differ in one semantic
input. A missing consequence signals incompleteness. An unjustified merge
is a soundness defect and blocks migration of that route. A test suite
provides evidence for the rules, never a proof of their soundness.

For implementation changes follow the [efficiency contract](../docs/internals/verification-efficiency.md)
and [raise-lower principle](../docs/internals/raise-lower-principle.md).
Run the scaling suite for representation changes. For lowering or evaluation
changes compare `scripts/audit.sh fact-stability` before and after, reporting
differences, refusals and path counts. Ship any new proof-visible form with
its Surface spelling and expansion tests. Verify the full development gate
on 8 GB without swap and record peak memory and elapsed time at migration
milestones. Keep the existing gate budget.

### Measured work

The [shared fold](../src/scaling_tests/kernel/equality_graph/terms/congruence/substitution_tests.rs)
uses the previous body twice at every level. In one test the free input
appears inside the shared expression. In the other it is the displacement
of a pointer whose width is the shared expression. Merging the offsets
leaves that width unchanged. The
[rewrite test](../src/scaling_tests/kernel/proof/machine_source_match/tests.rs)
compares a call with a sum of increasing depth, in both orders.
The [shift and read tests](../src/scaling_tests/kernel/equality_graph/terms/shared_machine/tests.rs)
vary the number of parent applications and intervening writes separately.
These are deterministic work counts in the test configuration. The tests
bound growth so that small changes to instrumentation remain possible.

| Operation | 16 | 64 | 256 |
| --- | ---: | ---: | ---: |
| Register two shared folds | 295 | 967 | 3,655 |
| Merge their free inputs | 490 | 1,834 | 7,210 |
| Look up a registered fold | 2 | 2 | 2 |
| Register two folds with a shared pointer width | 306 | 786 | 2,706 |
| Merge their free offsets | 103 | 103 | 103 |
| Look up a registered fold with that width | 1 | 1 | 1 |
| Distinguish a call from an arithmetic expression | 1 | 1 | 1 |
| Merge the counts of paired shifts | 215 | 839 | 3,335 |
| Merge two unrelated variables in the same graph | 11 | 11 | 11 |
| Look up a registered shift pair | 2 | 2 | 2 |
| Register a selected read after intervening writes | 19 | 19 | 19 |
| Register it with earlier versions already indexed | 12 | 12 | 12 |
| Look up the read again in either graph | 4 | 4 | 4 |

### Development gate

At `6f4dda240f`, both runs of `scripts/check.sh` passed all 10,561 selected
library tests and five fixture suites, including 60 example projects and
5,831 Markdown tests. Each run had a fresh four-CPU cgroup with a limit
of 8,000,000,000 bytes and swap disabled. The tools were Rust 1.98.1
and nextest 0.9.146. Dependency sources and the pinned C++ and Rust
frontends were present. The first run started with an empty test target.
The second reused its artifacts.

| Run | Elapsed | Sampled anonymous + kernel peak | Peak including file cache |
| --- | ---: | ---: | ---: |
| Cold | 25m 10s | 7.13 GB | 8.00 GB |
| Warm | 7m 24s | 2.83 GB | 3.40 GB |

Memory uses decimal GB. We sampled the sum of `anon` and `kernel` in
`memory.stat` every half second and read `memory.peak` at exit.
Both runs used zero swap and recorded no out-of-memory events. The
largest compiler process observed was the kernel test build at 7.15 GB
resident (`VmHWM`). This includes mapped files and overlaps with the
cgroup's anonymous memory.
The cold run exceeded the ten-minute reporting budget. The warm run
finished within it. See the [gate measurements](../docs/internals/testing.md#measurement-evidence)
for the low-memory build settings.
