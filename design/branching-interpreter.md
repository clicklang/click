# One branching interpreter

**Implemented.** [Proof objects](../docs/internals/proof-objects.md#branching-and-shared-continuations)
describes the checking rules. This document explains who owns each control
decision and how to test the boundary.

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

## Why the cursor belongs to the interpreter

Consider [four splits inside a resource scope](../mdtests/with_sequential_surviving_arms.md).
Each split has a private return and one survivor. The survivor still sees
the open resource at the fourth split. Only after leaving the block can
the next sibling reopen it. The assertion there runs once. A private
return must restore the resource and prove its own obligations without
ever seeing that assertion.

Previously a scoped driver and an ordinary driver each interpreted the
result of the same split. They had different rules for transferring a
tail, advancing a surviving arm and restoring a resource. In the current
[interpreter](../src/surface/proof/driver/branching.rs) the split suspends
one cursor. The scope adds a restoration to the frame. It does not need a
separate way to schedule a split.

## Algorithm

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

## Control and evidence

All the entry points below are in [branching.rs](../src/surface/proof/driver/branching.rs).
They share `ArmResult`, sequence transitions and the fold over covered
arms. Different contexts can use different state and evidence types.

| Context | Interpreter owns | Context supplies |
| --- | --- | --- |
| [Live execution](../src/surface/proof/driver/execution.rs), including `with` | `interpret_execution_sequence` suspends the parent frame, enters a child and resumes the parent. `LiveArm` consumes the finish permission and the checked C boundary at the relevant step. | One node dispatcher for ordinary and scoped execution, checked branch entries, joins and resource operations. |
| Binary and wide splits | `interpret_pair` and `interpret_partition` classify live, finished and excluded arms and retain their order. | Case coverage, C edges, call outcomes, source identities and compatible state merges. |
| [Loop proofs](../src/surface/proof/execution_planning/loop_planning.rs) | True guard paths join before `interpret_iteration_sequence` runs the maintenance script once. `interpret_guard_sequence` transfers the false guard at the written finish. | Checked back edges, private returns, restoration of the selected resource and the iteration tree. |
| [Proposition proofs](../src/surface/proof/driver/scripts.rs), including the joint `initialize` goal | `interpret_script` handles transfer to the enclosing goal, including after closing a local obligation. | Propositions, facts and checked proof steps. |
| [Returned paths](../src/surface/proof/driver/claims.rs) | `interpret_return_schedule`, `interpret_partition_sequence` and `SequenceStack` retain lexical scopes, private suffixes and the source occurrence of each continuation. | Coverage, deferred bindings, [contract obligations](../src/surface/proof/proof_object/fixed_state_steps.rs) and evidence in the applicable fact context. |

There are legitimate differences. Loop maintenance constructs iteration
evidence. Pure proofs check propositions. Post-return partitioning establishes
coverage and final checking consumes it, sometimes under a different fact
root. Preserve those phases and their kernel checks. A certificate traversal
may visit multiple leaves. It must not restart a shared source script for
each leaf. Expansion must render the resulting evidence without deciding
which paths should have run.

## Acceptance and cost

- [Interpreter tests](../src/surface/proof/driver/branching.rs) exercise the
  stack directly, including nested scopes, transfer after local closure,
  restoration order and unreachable continuations.
- [Source and replay tests](../src/surface/tests/expansion_tests.rs)
  compare the same split at zero, one and two resource depths. They check
  selected arms, private exits, failing interfaces, source locations and
  checked-only replay. Expanded C branches retain `branch` and use the ordinary node
  dispatcher. Private continuations use `finish()`, and a nested
  `ensuring` is still checked. The [negative continuation case](../mdtests/outcomes_in_branch_arm_continuation_goes_after_the_if.md)
  keeps the shared successor inside its enclosing C boundary.
- [Execution scaling tests](../src/scaling_tests/surface/proof/driver/execution.rs)
  count visits to the same written assertion, including through nested
  calls and after a private finish. Keep
  `each_enclosing_scope_runs_its_continuation_once` and
  `scoped_private_exit_checks_each_assertion_once` as regression tests.
- Scheduling is fast checking. Read the next node by cursor, enclosing
  target by frame and pending evidence by stack top. Charge once per
  visited node, arm and pushed or popped frame, plus actual restorations
  and evidence produced. Keep persistent fact contexts. Do not scan the
  pre-fork history, copy the suffix per arm or charge sibling chains as
  nested source depth. Compare 2 and 8 sequential splits and arm widths
  with the same suffix, then vary only the pre-fork history. The nightly
  test repeats this at 8 and 64.
- Check generated nesting separately from scheduling.
  `sequential_surviving_cases_expand_at_their_written_depth` verifies that
  a series of single-survivor splits keeps the following statements as
  siblings in expanded source and replays without search. Nightly coverage
  extends this series to fourteen splits.
