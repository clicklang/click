# Canonical kernel term design

Implementation in progress. This plan builds on [kernel types](kernel-types.md). The central
requirement is substitution. Once the kernel knows two values are equal,
every well-typed predicate on those values must respect that equality.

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
  Charge maintenance to changed entries and new consequences. Proposed
  deterministic work tests at 16, 64 and 256 vary application depth
  (`term_depth`), affected uses (`merge_fanout`) and intervening stores
  (`read_versions`). Independently grow unrelated classes, definitions and
  memory history. Measure registration, merge and repeated query separately.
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
| Checked premises | Equality of the selected offsets, structured addresses, complete pointers, provenance, mathematical integers, same-width words or same-datatype values. A true logical Boolean equality joins its Boolean operands. |
| Address definitions | Affine normalization, named displacements and definitions of typed pointer reads stay within the structured address or exact offset domain. Projecting a numeric address gives a 64-bit equation. Cancellation needs the same block. A product used as an exact displacement needs a non-wrapping witness. |
| Application signatures | Same head applied to the same argument classes. This is the only rule allowed to merge partial applications. |
| Datatypes | The same constructor in one class gives equal fields. Different variants give a contradiction. A known constructor lets a match reduce to its selected arm with scoped bindings. |
| Pointer components | Equality of complete values transports provenance, bounds and any wide count. A checked read bridge links the corresponding read domains. Neither rule follows from equality of numerical addresses. |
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

Land one family at a time. For each migrated operation, name its typed
head, semantic operands, retained source data, domain obligations and any
extra inference rules. Move construction and consumers together. Compare
old and new behavior in tests while migrating. Keep one production path
responsible for each inference.

### 1. Equality and congruence audit

Start at [graph inputs](../src/kernel/equality_graph/inputs.rs) and trace
both admitted facts and internal consequences into
[closure](../src/kernel/equality_graph/terms.rs). Include Boolean truth,
constructor fields, conversions, affine offsets, pointer components and
checked reads. Record the rule, result sort, scope and required evidence
for each route. Replay inputs alone omit derived unions.

Make each rule construct a compatible pair at its source. Keep raw class
IDs private to closure. Account for internal sorts such as partial
applications and bit carriers where the source type alone is insufficient.
Use test instrumentation to report the generating rule and sorts on a
mismatch. Avoid a production pass that rechecks existing derivations.

Start the regression matrix in
[ordinary expression tests](../src/kernel/equality_graph/ordinary_expression_tests.rs).
For each operand position, compare applications before and after learning
`a == b`, then repeat with the equality learned before registration.
Keep a cloned sibling without the premise. Also test a weaker fact that
must leave the complete operands distinct.

**First case.** At `7dd04760a7` a direct graph probe varied both operands
of ten binary operators at 32 and 64 bits in both registration orders.
Four of 80 queries missed congruence. With equal unsigned 64-bit counts
`a` and `b`, the graph missed both `x << a == x << b` and
`x >> a == x >> b` in both orders. The
[machine registrar](../src/kernel/equality_graph/terms/shared_machine.rs)
uses `OpaqueMachineCount` there. Reproduce this as a permanent test and
connect counts to their actual typed operands. Preserve count validity
checks. This measures graph recognition only. It supplies no example of
an invalid merge.

**Exit** — Every union route has an identified justification and sort.
The shift cases pass, sibling isolation holds and the remaining opaque
operations have named migration stages.

### 2. Canonical term vocabulary

Extend [KernelTerm](../src/kernel/primitives/kernel_term.rs) in place.
Give each constructor a single description from which formation and
registration obtain the result type and ordered semantic children.

- Variables use resolved identities. Literals carry exact typed payloads.
- Applications use a resolved declaration or primitive, instantiated type
  arguments and semantic parameters. Overloads and different instantiations
  stay distinct even with identical printed names.
- Constructors identify their datatype and variant. Projections identify
  the field or observation and its domain. Include conditions and both
  branches of a conditional.
- Binders describe their sorts and scope over each child. Use bound
  positions for alpha-equivalence and preserve free identities. Cover
  matches, quantified expressions and folds with nested shadowing.

A specialized Rust node can expose this description directly. Reuse
shared children and retain exact producer data separately for raising.
Keep lowering independent of class representatives.

**Exit** — A generic traversal sees every semantic child of the migrated
forms. Formation rejects bad applications. Alpha-renaming preserves
identity, changing a free variable does not, and existing proof-visible
forms round-trip through Surface.

### 3. Machine values and observations

Use `Bits<n>` as the common semantic carrier where operations depend only
on bits. Preserve the declared source format. Model signed and unsigned
integer interpretations, low-bit truncation, extension and reinterpretation
explicitly. For example, the same eight bits `0xff` denote −1 under signed
interpretation and 255 under unsigned interpretation.

Keep division, remainder, right shift and ordering sensitive to their
interpretation. Preserve overflow and shift obligations even where a
result shares a bit operation. Map the existing
[conversion rules](../src/kernel/equality_graph/terms/machine_relations.rs)
to their precise hypotheses. Width reduction loses information.
Same-width signedness changes preserve bits. Retain the written count's
format for mixed-width shifts. Keep IEEE predicates separate.

**Exit** — Exercise supported widths, signedness pairs and operand positions.
Check valid cast compositions and reject converse truncation, invalid
counts, signed overflow and inference of bit identity from IEEE comparison.
Retain the [machine integer](machine-integers.md) behavior.

### 4. Pointer values and observations

Build on the tuple already used by
[pointer application registration](../src/kernel/equality_graph/terms/congruence.rs).
Give complete pointer values lazy projections for numerical address,
allocation origin, selected bounds and wide-pointer metadata where present.
Keep structured block-relative addresses and exact offsets distinct from
wrapping numerical addresses. Preserve the dedicated null rule.

Route stated pointer equality and equality derived through constructor
fields through the same full-value merge. Let ordinary congruence propagate
to requested projections. Retain indexed affine reasoning and the evidence
needed by resource checks. Retire duplicate component propagation only
after checking both sources of equality in both registration orders.

For [pointer-carrying integers](pointer-integer-representations.md), expose
the number to numeric expressions. A cast back that depends on the retained
record consumes the complete execution value. A numeric alias cannot
synthesize the record. Preserve existing copy and checked tag operations.

**Exit** — Verify [full equality transport](../mdtests/a_value_equality_can_transfer_pointer_provenance.md),
[one-past rejection](../mdtests/address_equality_does_not_grant_access_to_a_one_past_pointer.md),
[numeric word rejection](../mdtests/a_numeric_pointer_integer_fact_does_not_grant_bounds.md)
and [explicit transport](../mdtests/saved_word_explicit_transport.md).
Vary wide lengths independently and test equal pointers inside constructors.

### 5. Memory observations

Represent a pure read by its read kind, result type, version point,
address and any remaining semantic inputs such as array indices. Preserve
width, signedness and complete pointer metadata. Select the version point
by the assumption-free memory walk. Retain the written program point for
raising. Keep volatile events distinct.

Within a version, equal inputs suffice for congruence. Across versions
admit a particular read equation from checked evidence such as an
unchanged byte range. A key that erases memory may locate a candidate
only. Keep permission checks at the access and preserve the
[load model](loads.md).

**Exit** — Test aliases within one version, disjoint writes across versions,
overlapping writes including partial pointer overwrites, and
[different read kinds at one address](../mdtests/a_byte_read_is_not_the_int32_read_at_its_address.md).
Replay the same proofs with historical program points.

### 6. Uniform congruence and substitution

Use the stage 2 descriptions for generic application registration,
reindexing after merges and scope-aware rewriting. Key a registered
application by its typed head and ordered child roots. On a union update
affected uses and enqueue consequences until closure. Newly registered
applications see earlier merges immediately. Keep branch-local indexes
persistent. Rewriting under a binder must shift or freshen bound names
and respect the scope of the equality premise.

Keep specialized rules for evaluation, constructor injectivity, match
reduction and arithmetic. Test them separately from congruence. A useful
distinction is that equal arguments imply equal calls even when the
kernel cannot evaluate either call.

**Exit** — Apply the stage 1 matrix across all pure constructors, including
nested applications, predicates and projected reads. Introduce a fresh
uninterpreted function in a test declaration with mixed argument types.
Prove substitution at every position without editing the equality engine.
Check that equal results alone never identify its arguments.

### 7. Retirement of redundant representations

Inventory remaining opaque wrappers, parallel keys, forwarding tables and
per-family merge paths. For each, identify the consumer and the semantic
distinction it preserves. Remove duplicates once all callers use the
canonical description. Keep exact source identities, scoped proof evidence
and specialized indexes with a distinct job. Document each remaining opaque
leaf and why it has no substitutable children.

**Exit** — Repeat the fresh-function test through lowering, checking,
expansion and replay. Confirm a new pure declaration needs no equality
code. Update the design index and implementation references with the
remaining boundaries and measured scaling results.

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
