# Smart tactics: fast checking and enforceable search boundaries

Soundness: incomplete. A cell named once by a selected program point and once
by its memory state gets two terms no rule relates, so a fact stated with one
does not prove a goal stated with the other: Click can refuse a true claim.
No false acceptance is known. Removing a legacy checking route
must keep ownership, aliasing, initialization, width,
lifetime and provenance refusals, and an unproved separation is never
permission to write or preserve a value.

## Goal

A simple checking operation costs its explicit input and necessary state
delta, up to indexing factors; ambient facts, owners, aliases, cached
observations and execution history must not make it slower. Discovery belongs
in budgeted, expandable search whose expanded steps obey the same rule. See
[Verifier design](../docs/internals/verifier-design.md) and
[Verification efficiency](../docs/internals/verification-efficiency.md); the
operation inventory, its scoped evidence and coverage gaps (R1, R2, F2, L1,
C1, J1, M1, E1, Q1), the prevention mechanisms, and the memory-history
checking boundaries are in its
[operation audit ledger](../docs/internals/verification-efficiency.md#operation-audit-ledger)
and [memory-history checking boundaries](../docs/internals/verification-efficiency.md#memory-history-checking-boundaries).
This item tracks the remaining program-point migration. The ledger records
coverage and evidence for the broader checking and search boundaries.

## Program-point memory migration

Finish migrating the remaining producers of memory-named reads.

Execution history supplies point identities and records the effects between
them; a read is named at a version point
([memory model](../docs/concepts/memory-model.md),
[point-named reads](../design/point-named-reads.md)). Naming reads now goes
through the touch index (`last_same`, `last_same_named_cell` and
`last_same_version_point` in `src/kernel/resource_tracker/mod.rs` ask
`ProgramPoint::unchanged_since`), and so do the pointer and load equality
checks in `src/kernel/memory_history.rs`, which read a cell's value with
`memory_shown_cell_value` at the version the index names. Two loads of one
cell are one value when the index names one version for both
(`touch_load_equality`); a cell a fact keeps across a step is carried with an
explicit `preserve`. Wide-read observations
(`wide_read_observations_have_value`) and their read-resolution diagnostic use
the same touch-index versions.

Two defects motivate the migration:

- **Quadratic naming.** For a cell no store wrote, the walk costs the stores
  into its block since the block's last version, so naming a fresh cell
  after each of `n` stores costs quadratic total work. The fresh-read step
  shapes, including reads through a loaded pointer, no longer reach it
  (`fresh_reads_after_same_object_stores_cost_the_same_at_every_position`,
  `step_shape_scaling_tests.rs`).
- **Mixed read naming.** A slice must move every producer of a read kind
  together, or a cell gets a point-named term and a memory-named term (see
  the Soundness paragraph). `crate::kernel::mixed_read_names::capture`
  reports each such cell the equality graph registers, with the line that
  built the memory-named read; the nightly
  `every_mdtest_reports_its_mixed_read_names`
  (`src/surface/tests/execution_tests.rs`) lists all origins and fails on
  any mixed name, a verifier thread panic or an empty run.

The unfiltered audit on the `a60fb8df65` corpus found zero mixed names in
6,742 mdtests. It covers integer reads registered in the equality graph.
Other read kinds and paths that never register both forms need separate
coverage. Run the audit with:

```sh
cargo test --locked --lib every_mdtest_reports_its_mixed_read_names -- --ignored --nocapture
```

Set `CLICK_MIXED_READ_NAMES_ONLY` to a fixture stem for diagnosis. Unset it
for the full run.

The memory-keyed naming walk (`cell_last_same_version_point`,
`block_last_same_version_point`) and its `click audit legacy-walk` counter
are deleted: naming reads at points left them no callers. Run the mixed-read
audit before and after each remaining slice.

Both `materialize_composite_resource_memory` and
`instantiate_composite_resource_body_resources` in
`src/surface/proof/resources.rs` select the incoming state's program point
before traversing the body. Keep this point fixed as earlier clauses expose
cells to later clauses. Recheck standalone validation and proof-only
materialization when changing these paths.

Remaining coverage to check against the point model:

1. Attach initialized and uninitialized access-segment ranges to the entry
   root, keeping the definedness refusal.
2. Carry versions through straight-line effect batches, joins where both arms
   preserve the cell, calls with checked disjoint write footprints, and
   point-based loop views.
3. Carry an exact read's selected point through lowering, keys and raising;
   migrate other fixed-offset scalar reads (Booleans first; floats checked
   separately), then pointer and function-pointer reads with provenance,
   bounds and callability intact.
4. Extend address coverage to parameter and heap storage (fixed offsets
   first; symbolic offsets as a separate slice, with checked evidence naming
   the written storage), and reads assembled from bytes.
5. Check reads without a recorded point identity. In
   `src/surface/proof/surface_synthesis.rs`, `synthesize_at_read_origin`
   still uses `synthesize_at_memory` for these reads. Identify which producers
   require that path before removing it.

Use the existing point selectors when checking this coverage.
`parameter_load` and `last_same_named_cell` use `unchanged_since_extent`.
`canonical_cell_load` delegates to `canonical_cell_read`, which tries a
point-named read before selecting a read by width. For array arguments,
`array_ref_argument_point` in `src/kernel/spec.rs` consults the indexed
version, the certified view and then the block selector.

For each slice, test which point it selects, its raise/lower round trip, and
bounded work as unrelated history grows. Use `cell_version_on_path` only for
diagnostic comparisons in tests; production selection stays indexed. Keep the
[checking boundaries](../docs/internals/verification-efficiency.md#memory-history-checking-boundaries)
and their expansion/replay controls passing, and keep negative fixtures
reaching their intended refusals rather than prerequisite failures.

**Regression.** The loaded-pointer step shape is one of the fresh-read
shapes that must not drift with the history before it.

**Violated invariant.** A read is named by its version point alone; checking
does not scan execution history, and every producer of a read kind names it
the same way.

**Acceptance.** The memory-keyed naming walk and `click audit legacy-walk`
are deleted (done); `every_mdtest_reports_its_mixed_read_names` reports no cells;
ordinary fixtures and expansion/replay with implicit solving disabled pass
without changing C or weakening contracts.

## Transport retirement

The written tactic, dispatcher, legacy frame planner and transition-context
rebuild have been removed. The proof corpus has no remaining written tactic
calls. A theorem named `transport` is an ordinary declaration. Internal
planners may still discover how a fact survives a write. Expansion must
express that evidence with ordinary steps such as separation, `preserve`,
fact lookup, rewriting and theorem application.

Keep these controls passing during the memory migration:

- `rejects_removed_transport_tactic` checks the parser refusal.
- `single_write_transport_expansion_replays_without_search` checks expansion,
  replay without implicit solving and rejection of an overlapping write.
- `complete_replay_allows_direct_close_and_refuses_its_search_fallback` in
  `src/bin/click-audit/tests.rs` checks the stronger boundary. Complete replay
  accepts the expanded proof and rejects the original closer that needs
  search. Checking the spelling of expansion output alone cannot show this.
