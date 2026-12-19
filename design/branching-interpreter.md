# One branching interpreter

**Proposed.** This review uses master `1fde594af4`, including #7490.
[Proof objects](../docs/internals/proof-objects.md) describes current behavior.
This proposal changes ownership of decisions inside the checker. It requires
no new source syntax, proof rules or search.

## The decision

Only the interpreter may take the next written tactic. A proof context
supplies the meaning and evidence of a step. It can report that a C return
was reached, for example. It cannot walk the remaining siblings to decide
what happens next.

Use this test in review. Imagine adding a split with a new kind of coverage
proof. Its author should supply coverage, arm bindings, compatible state
merging and evidence construction. They should never have to implement how
a surviving arm gets the next tactic inside a nested `with`, or how
`finish()` interacts with an enclosing join.

## What remains duplicated

The [shared driver](../src/surface/proof/driver/branching.rs) already
has a common arm fold, sequence traversal, enclosing goal tracking and
pending joins. The gap is between checking a node and choosing the next
node. Sharing an iterator alone leaves that choice to its callers.

For example, follow a binary proof `if` with one private departure in
[execution.rs](../src/surface/proof/driver/execution.rs). Both
`advance_live_region` and `advance_open_node` call `interpret_execution_cases`.
Both handle `CaseProgress::Resume` by retaining a pending case and
continuing with the survivor. Ordinary execution also handles `Tail` and
`ContinueRight`. Scoped execution disables the tail optimization, rules
those results out with `unreachable!`, converts the rest to
`PartitionProgress` and returns a boolean to its caller. A resource
operation needs to distinguish replacing a live body from retaining a
checked join. That difference does not require a second scheduler.

[The mixed scope fixture](../mdtests/with_sequential_surviving_arms.md)
gives an observable test. Four consecutive splits leave private returns.
The survivor still sees the open resource at the fourth split. Only after
leaving the block can the next sibling reopen the same resource. The
assertion there runs once. A private return must restore the resource and
prove its own obligations without ever seeing that assertion.

## Target algorithm

Keep a cursor for each active sequence. A frame owns its next sibling,
nearest enclosing goal, source occurrence and any restoration or pending
evidence. A split owns its continuation until it transfers it exactly once.
The following describes control, independent of the Rust representation.

1. Take one node. Ask the context to check a leaf, prepare a split or open
   a scope. Only the interpreter descends into a child sequence.
2. For a split, obtain the covered arms and their starting states. Enter
   each applicable arm with its local obligations. Keep the split's suffix
   out of the arms. A selected arm uses the same completion rule.
3. At a written `finish()`, switch that arm to the nearest enclosing proof
   goal. Check the remaining private steps there. A checked refutation
   also leaves the join. Keep evidence for both. Never scan later tactics
   to predict a departure.
4. On arm completion, require the join obligations of surviving arms.
   Ask the context to validate compatible program points and obligations
   and merge common facts and resources. A single survivor still owes
   `ensuring`. With multiple survivors check the suffix once on the merged
   state. With one, hand it the same cursor. With none, retain the checked
   departures and diagnose an unreachable written continuation according
   to the enclosing block's rules.
5. On scope exit, restore the resource before advancing outside. Private
   exits unwind the boundaries they cross. A restoration is not a written
   sibling. Complete pending certificates inside out, preserving arm
   identities, source attribution and the original proof owner.

Keep C return distinct from proof completion. A returned proof can still
check contract tactics. It cannot rejoin a live C frontier. Likewise a
completed local obligation can still be followed by a written `finish()`.
Reducing these outcomes to a single “done” flag loses information.

## Boundaries and migration

Each row has a deletion criterion. Prefer retaining the existing typed
drivers as adapters over introducing a universal proof state.

| Order | Work and evidence to preserve | What should disappear |
| --- | --- | --- |
| 1. Execution transitions | Start with the binary example above. Give the interpreter one operation that consumes the checked split result, retains evidence and chooses the next cursor. Exercise ordinary and scoped execution, including tail transfer. | The two consumers of `CaseProgress`, the impossible scoped tail case and the scoped boolean translation for this split. |
| 2. Execution dispatch | Extend the same operation to multiway cases, matches, switches, C branches and call outcomes. Keep opening, restoring and validating the body in `ProofScope`. | The parallel split dispatch in `advance_open_node`. Entering a scope should change the resource context alone. |
| 3. Other sequences | Audit `interpret_iteration_sequence` and `maintenance_pair`, `interpret_script` in pure proofs, and the post-return stack used by `claims.rs` and `fixed_state_steps.rs`. Feed the same control decisions from their typed results. | Any local choice of which sibling to run, which enclosing goal to resume or whether to visit a shared suffix. Keep adapters already limited to evidence and input decoding. |
| 4. Audit the boundary | Trace every consumer of a remaining sequence or arm result. Verify that only the interpreter advances a source cursor. | Residual scheduling flags, duplicated reachability checks and callbacks that run the parent's suffix. Stop when this audit passes. |

There are legitimate differences. Loop maintenance constructs iteration
evidence. Pure proofs check propositions. Post-return partitioning establishes
coverage and final checking consumes it, sometimes under a different fact
root. Preserve those phases and their kernel checks. A certificate traversal
may visit multiple leaves. It must not restart a shared source script for
each leaf. Expansion must render the resulting evidence without deciding
which paths should have run.

## Acceptance and cost

- Compare the same split outside and inside one and two scopes, with zero,
  one and multiple survivors. Include a selected arm, nested private
  finishes, a failing `ensuring`, an unreachable sibling and an incompatible
  live join. Check failure location as well as acceptance.
- Exercise the applicable combinations in pure proofs, live execution,
  maintenance and post-return checking. Verify source, expand and replay
  checked-only. Use source-site counts to catch repeated work even when
  the proof succeeds. Keep `each_enclosing_scope_runs_its_continuation_once`
  and `scoped_private_exit_checks_each_assertion_once` as regression tests.
- Scheduling is fast checking. Read the next node by cursor, enclosing
  target by frame and pending evidence by stack top. Charge once per
  visited node, arm and pushed or popped frame, plus actual restorations
  and evidence produced. Keep persistent fact contexts. Do not scan the
  pre-fork history, copy the suffix per arm or charge sibling chains as
  nested source depth. Compare 8 and 64 sequential splits and arm widths
  with the same suffix, then vary only the pre-fork history.
- Distinguish scheduling from rendering. Fourteen sequential binary
  `cases` in a local scope probe verified directly, but expansion nested
  subsequent cases inside survivors and hit the parser depth limit.
  Check generated nesting separately before attributing a replay failure
  to repeated checking.
