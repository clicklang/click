# Finish the KernelTerm / SurfaceTerm split

`SurfaceTerm` represents source expressions. `KernelTerm` is the typed,
immutable expression DAG used by evaluation, storage, checking, rewriting,
and raising. Typed views can carry the declaration and spelling needed by
each caller. Memory state, resources, allocations, and execution events can
remain opaque semantic payloads.

`OldConditionTerm` and its Boolean compatibility paths are gone.
`OldMachineTerm` and its compatibility paths are the remaining migration.

## Remaining work

### Refresh the deletion probe

On a scratch branch based on current master, temporarily remove the native
adapters and group compiler errors by the first production caller that needs
each adapter. Try the full deletion under the default and `fast-gate`
configurations, including all targets. Track the remaining callers on the
deletion PR. The previous probe gives starting points for both runs.
[Deletion probe](https://github.com/clicklang/click/pull/5719)

### Move the remaining callers to retained values

- **Execution, storage, and calls.** Settle the retained scalar payload of
  `ProgramValue` and how execution returns it with its carrier and obligations.
  Move the remaining native output callers, including enum-field projection.
  Call readers should borrow the selected name and ordered argument slots,
  including descriptor-only arguments, from the first access. Reading one slot
  should leave the complete output and sibling slots unmaterialized.
- **Machine expressions and predicates.** Move the remaining cast,
  conditional, match, and predicate fallbacks to typed operands. Keep format,
  signedness, match and fold binder scope, and checked refusal behavior.
- **Memory, quantities, and replay.** Migrate the remaining selected-read, count,
  fold, and comparison callers in storage, substitution, proof replay, and
  Surface raising. Storage keys can share numeric identity. Raising and
  certificates must recover the selected producer's spelling, declaration,
  type, read point, cell, and load kind. Check equal-key producers in both
  insertion orders and across sibling branches.

Work on independent callers in parallel once their input and output
interfaces are clear. Use the probe to verify that each migrated path no
longer needs its legacy adapter.

### Delete the old machine representation

Remove `OldMachineTerm`, legacy operand alternatives, old-tree caches, and
compatibility constructors and exporters. Merge when the supported targets
compile without either old enum and the branch gate passes.

A machine word passed to a pure function has two argument forms,
`PureFunctionArgument::Value` and `PureFunctionArgument::SharedMachine`, which
denote the same value. Until `SharedMachineIntegerTerm` carries exact producer
payloads (selected read spellings, call producers, 64-bit producer keys),
`ArgumentKey::shared_machine` and the hand-written `PureFunctionArgument`
comparisons make the two forms equal. Once it does, build only
`SharedMachine` for machine words, keep `Value` for other program values, and
delete both transitional pieces.

## Validation for closure

Run the integration gate, deterministic scaling tests, regular-corpus
fact-stability audit, raise/lower census, and checked expansion and replay on
one merged deletion SHA. Use the commands and baseline linked from the
[deletion probe](https://github.com/clicklang/click/pull/5719).

Require zero fact-stability differences. Check exact round trips, successful
and refused proofs, binder scope, historical read identity, and branch
isolation. Measure related DAG growth and unrelated context growth in
deterministic work units. Common operand paths should avoid repeated
whole-tree export. Resolve representation, round-trip, rule-parity, and
scaling regressions before removing this roadmap item.
[Raise/lower principle](../docs/internals/raise-lower-principle.md)
