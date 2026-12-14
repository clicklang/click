# Point-named reads: one name, and the relations it needs

Status: approved (2026-11-23); plan revised 2026-11-30 ("Plan"): read terms
lose their memory snapshot in four steps. Step 4's design (the path-graph
context) approved 2026-12-03. P0 is implemented, and logical
integer reads ask `ProgramPoint::read_version`.

## Regression coverage

The nightly test `every_mdtest_names_each_read_once` checks integer
reads registered in the equality graph. For each memory state, address and
read kind it fails if both point and memory names occur. It reports the
producer of each memory-named read before failing. A verifier thread panic
or an empty selection also fails the test. The same verification checks for
distinct names that assumption-free load equality proves denote the same read.

```sh
cargo test --locked --lib every_mdtest_names_each_read_once -- --ignored --nocapture
```

Set `CLICK_MIXED_READ_NAMES_ONLY` to a fixture stem for diagnosis. Unset it
for the full run. Set `CLICK_REPORT_LOAD_VARIABLE_FACTS=1` to also print the
load-variable fact census for the selected fixtures. Nightly skips that report.

The unfiltered run on the `a60fb8df65` corpus found zero
mixed names across 6,742 fixtures. This result does not establish that every
read has a point. The audit cannot detect a producer that only uses memory
names or a read kind outside the integer registrations.

When extending coverage, check the selected version and the raise/lower
round trip through joins, calls, loop views and composite resource bodies.
Keep the body's incoming point fixed as earlier clauses expose cells to
later ones. Check uninitialized access separately from initialized ranges.
Exercise typed reads, pointer provenance, symbolic offsets and reads
assembled from bytes. For a read without a point ID, `synthesize_at_read_origin`
still uses `synthesize_at_memory`. Identify its callers before removing that
path. The [memory-history checks](../docs/internals/verification-efficiency.md#memory-history-checking-boundaries)
cover the independent cost of selecting a version.

## Problem

A read named by its program point and the same read named by a memory
snapshot can become two terms that no proof rule relates. Migrate all
producers of a given read shape together. The original attempt to migrate
all shapes at once exposed dependencies on the old equality rules.

The general slice tried on 2026-11-22: a read of a caller cell at a symbolic
offset is named at the start of the recorded suffix in which every step left
caller storage alone. It was selected inside the shared entry selectors, so
every producer that asks for a caller cell's version got the same answer. The
legacy walk cannot cross such a write for a symbolic offset either, so the
version is the same place the walk stops. On the gate harnesses (local branch
`codex/caller-storage-reads`):

| variant | examples failing | mdtests |
| --- | --- | --- |
| master | 0 of 59 | pass in about 9 minutes |
| suffix version | 20 of 59 | 78 failed; the harness hit its 20-minute limit after 5,872 of them |
| suffix version, skipped when the memory holds the cell | 14 of 59 | not run |

Almost every failure is a frame step: "this value is unchanged across that
store or call". Either the direct check in `close()` does not find a premise that prints like the
goal, or the implicit tail exhausts its budget on that question.

The cause is not the rule. Today a read can be named in three ways, and each
relation proofs depend on was written for one of them. Renaming a read class
removes it from the relations that held it.

## How a read is named today

1. **By a value the memory holds.** A memory state caches cell values. A read
   of a cached cell is that value, and a cell holding its own earlier read is
   that read (`docs/internals/raise-lower-principle.md#a-read-names-its-version-point`).
   This is what keeps a field one term across a loop head or a disjoint call:
   the memory carries the term forward. It costs nothing per read.
2. **By the legacy walk.** A read of an uncached cell is named at the oldest
   memory state the assumption-free walk reaches. It is keyed by that state
   (`ReadKey::Memory`). Two paths with equal memory share the name.
3. **By a program point.** The point indexes (`program_point.rs`: indexed
   writes, call outputs, function entry, the entry-writes record, static and
   array versions) select a version, keyed by point (`ReadKey::Point`).

Producers pick among these in different orders. The C read path selects an
entry version before it looks for a cached value (`eval/expression.rs`, the
`entry_read` choice ahead of `evaluate_retained_memory_load_paths`). Logical
reads look for the cached value first and drop their point for integers
(`evaluate_logical_memory_load_paths_at`). Resource-body lowering names fields
at the resource's source point. A quantifier rename rebuilds reads from bare
memory (`reasoning/substitution.rs`; it now keeps entry and exact selections).

## The relations proofs depend on

| | relation | works for memory-named reads by | for point-named reads today |
| --- | --- | --- | --- |
| R1 | the same cell is one term while it is cached | the memory carrying the term | bypassed when a selector runs before the cached-value lookup |
| R2 | a read across a step that facts prove separate equals the read before it | an explicit `close()`; the fact-crossing walk is deleted | the touch index names one version for both reads only when no step touched the cell (`touch_load_equality`); a fact-separated step needs `close()` |
| R3 | exact lookup: a goal finds a premise spelled the same | fact keys and comparison forms; the equality graph's projection edges | point reads are their own comparison identity, and projection edges are skipped for them (`register_logical_read_values`, `pointer_domain_read_key`) |

R3 holds whenever both producers chose the same version. It breaks only on
mixed names, which the census `kernel::mixed_read_names` reports. On master it
reports 53 cells in 49 mdtests, from 6 producer lines. R1 and R2 are where a
rename turns a free equality into a proof obligation, or into search.

## Proposal

### P0. One constructor for read terms (implemented)

Read identity had no owner: integer read terms were built directly at 69
non-test sites in 26 files, and the mixed-name census could attribute a read
only to the first code that built a bare point for its memory, which is not
always the code that built the read. The census now records the producer at
the constructor. Every integer read term is now built by
`OldMachineTerm::read_named(point, pointer, kind)`, or by
`OldMachineTerm::memory_read(memory, ..)` for the legacy memory name.
`build_support/read_construction.rs` holds other direct
`OldMachineTerm::MemoryLoad(..)` constructions outside test code to zero, so the
rule cannot erode. Both constructors take `#[track_caller]` in test builds:
the census can name the producer exactly, and a change to how reads are named
has one place to go. The other read representations
(`AlgebraicTermNode::MemoryLoad`, `KernelTermNode::MemoryLoad`) get the same
treatment when a slice reaches them.

### P1. One selection function, in one order

```text
A producer names a read in this order; step 2 is ProgramPoint::read_version:
  1. the value the memory holds for the cell (R1), if any
  2. the point indexes' version, if any
  3. the legacy walk (counted by `click audit legacy-walk`)
```

Every producer calls it: C reads, logical reads, resource lowering, folds,
substitution, and canonicalization of an existing read. Today each runs its
own cascade at its own place in that order. That is where both the mixed names
and the R1 breakage come from. Step 1 first preserves the mechanism that keeps
most frame steps free. The 20 → 14 result above is the evidence that it
matters. A slice then changes only step 2's coverage. The legacy walk shrinks
when step 2 answers more, and is deleted when step 3 is unreachable.

This is not behavior-neutral. A producer's order is tied to more than naming:
- **Definedness.** The C read path's early entry selection refuses a
  materialized entry view (`entry_integer_version`). Moving it to
  `read_version`, which accepts one, let an owned but uninitialized cell skip
  its definedness refusal (two `owns_uninitialized_*` mdtests).
- **Cost.** Moving that selection after the evaluator's resolution steps kept
  every mdtest green but raised legacy-walk work on `examples/` by 17%, since
  those steps run the walk first.

Each producer moves with its checks, and with its legacy-walk work measured
before and after. Logical integer reads moved first
(clicklang/click#3982), with no change in walk traffic.

### P2. R2 for point-named reads: one hop, checked in the querying context

When a point-named read at version `S` meets a read of the same cell before
`S`, relate them when `S`'s own recorded step is proven separate from the cell
under the querying path's facts. The step is a store, a checked call or a loop
footprint. The check is `step_effect::affects` with those facts, the rule the
legacy walk already uses. On success the read at `S` equals the cell's version
at `S`'s predecessor, selected by P1.

It is one hop per question, like the deleted load-equality walk. A longer chain is
written as `have` links, as today. Nothing is recorded on the shared edge,
which stays assumption-free. The hop is asked where R2 is asked now: candidate
pairs from fact matching (`memory_loads_proven_equal`) and the
frame/`close()` tactics. It is never asked by scanning reads.

### P3. R3 needs no new mechanism

With P1, two producers of one cell at one point produce one term, and exact
lookup works as it does for memory names. The projection edges that point
reads skip exist to relate memory-named reads to their projection sources.
They go away with the legacy walk.

## Design check

```text
Design check
- Part: Memory (fast). P1 changes evaluation order, not search.
- Why this part: every evaluated read is named here.
- Fast: P1 reads the cell store (indexed), then the point indexes (indexed
  lookups already in place), then the legacy walk (unchanged and counted).
  P2 is one `affects` check on one recorded step per candidate pair, with the
  pair supplied by existing candidate selection; no new index.
  Scaling: P2 must cost the same as the history before `S` grows
  (deterministic work at 4 / 64 / 1024 unrelated steps).
- Fact-stable: P1 reads no facts. The cell store is memory, not facts. P2
  runs in checking, never during lowering.
- Failure: P1 falls back to today's route. P2 failing leaves the two reads
  unrelated, as for a memory-named read whose walk stops; the proof states
  the frame explicitly.
```

## Plan

Revised 2026-12-01. The goal is a read term that holds a program point's
identity and a cell, and nothing else: no memory snapshot, and no reference to
the path graph that holds one.

**End state.** A read term holds a `ProgramPointId` and a cell. The path graph
lives in a context outside terms, owned by the session: each point's memory,
the steps that reached it and its predecessors. Code that needs the memory a
read sees asks that context with the point's id. This is the only end state
the raise-lower principle allows. A point has Surface forms
(`statement(0).exit`, `at(label, ..)`, `call(f, j).effect`), and goals raise
through `synthesize_at_program_point`. A memory snapshot has none, so a read
that carries one cannot be raised and lowered back. Such a term is
serializable, and nothing can reason from a snapshot that rides along with a
read; the only way to learn what memory a read sees is the explicit lookup.

Shape 3 below is not yet this. A point-only read holds no memory field, but
its point holds a `PathLink`, an `Arc` to the node that holds the memory, its
steps and its predecessors. That is one indirection from holding the memory,
not free of it. Step 4 closes the gap.

A state that evaluates something memory-independent (a state-independent
fact, an argument-direct body, an array read by a function that reads no
memory) stands at no state: `ExecutionState::stateless()`, an array
reference or composite expansion with no point. It is never given a blank
memory to stand for none.

Every read is one of three shapes today:

1. **Memory only**: its point is `ProgramPoint::unplaced(memory)`.
2. **Point and memory**: every other read. A "point-named" read
   (`ReadKey::Point`) differs only in what it compares by; it still holds
   the memory, and code still reads that memory.
3. **Point only**: a point whose memory is the state its node recorded holds
   no memory of its own (`PointMemory::OfPoint`); its accessors read the
   node's. Every point is settled into this form when its view is the
   node's recorded state, so a read built at such a point holds only the
   point (`ProgramPoint::is_point_only`). Shape 2 is what remains: points
   that carry a view of their node's state, a walked state, or a memory with
   no node.

The plan moves every read to shape 3. Each step is a change whose effect can
be read off the code; a step that needs a census to choose is too large and is
split further.

1. **No memory-only reads.** Give every `ProgramPoint::unplaced` read a real
   point, one call chain at a time: the caller passes the point it has, or the
   read site gets a decision about what point it has. A place is no part of a
   read's identity, so no proof changes. Ends with deleting
   `ProgramPoint::unplaced` and `OldMachineTerm::memory_read`. Tests that use
   memory-only reads as fixtures for other features are converted to point
   reads.
2. **Every use of a read's memory is visible.** Route every place that takes
   the memory out of a read term through one accessor. No behaviour change;
   the accessor's callers are the work list. The accessor is where the end
   state lands: given a read's point, it returns that point's memory from the
   path-graph context.

   Done: the accessor is `ProgramPoint::seen_memory`, the memory this point
   sees, returned by value (an `Arc` clone) so the memory need not live in the
   point; no caller borrows memory from a point beyond the accessor call.
   `shared_memory`, `memory` and `into_shared_memory` are gone, and
   `ReadPoint` reaches it through `Deref`. `PathLink::memory` is test-only.
   Production callers, by why they need the memory (function names; files
   under `src/`):

   - **Values the memory holds for a cell** (read-over-write, stored and
     indexed values, typed cells). Step 3 replaces these with the cell store
     at the point or with an explicit fact.
     `kernel/eval/memory_loads.rs`: `evaluate_retained_memory_load_paths`,
     `evaluate_logical_memory_load_paths_at`, `symbolic_index_run_load`,
     `with_read_over_write_operand`, `memory_shown_cell_value`,
     `read_over_write_execution_value`, `stored_pointer_for_load`,
     `comparison_form_uncached`; `kernel/eval/byte_view.rs`:
     `declared_uint32_read_representation`, `indexed_uint32_byte_read`;
     `kernel/eval/memory_loads/scalar_reads.rs`: `holds_integer_arithmetic`,
     `comparison_source`; `kernel/primitives/term_operations.rs`:
     `canonical_loaded_value`; `kernel/primitives/memory_state.rs`:
     `symbolic_pointer_version_load`; `kernel/primitives/resource_algebra.rs`:
     `collect_memory_load_work_with`; `kernel/assumptions.rs`:
     `exact_materialized_load_fixed_point`,
     `register_cached_pointer_read_value`, `file_typed_pointer_read`;
     `kernel/assumptions/condition_reasoning/memory_conditions.rs`:
     `resolve_memory_load_value`; `kernel/proof/fact_reasoning/computation.rs`:
     `stored_int32_union_member`, `stored_int32_literal`,
     `stored_uint8_literal`; `kernel/proof/execution.rs`:
     `checked_interface_wide_read_equality`; `kernel/proof/term_rewrite.rs`:
     `rewrite_scalar_read`, `rewrite_registered_load`,
     `bits_with_match_reduction`; `kernel/reasoning/memory_resolution.rs`:
     `bitvector_terms_equal_for_memory_resolution_unmemoized`;
     `kernel/memory_history.rs`: `version_read_value`,
     `wide_read_observations_have_value`, `push_unary`;
     `surface/proof/surface_synthesis.rs`: `synthesize_boolean_cell_read`;
     `surface/diagnostics.rs`: `recorded_store_byte_width`.
   - **Facts about the state, not a cell** (which blocks exist, ended locals,
     loadable ranges, a state's memory installed or continued).
     `kernel/eval/memory_loads.rs`: `loaded_pointer_predates_block`;
     `kernel/functions.rs`: `consume`; `kernel/functions/composite_expansion.rs`:
     `evaluate_composite_resource_loadable_propositions`; `kernel/spec.rs`:
     `lower_spec_proposition_at_state_with_algebraic_bindings_one_in`,
     `lower_spec_memory_loadable_at_state_in`, `root`,
     `array_ref_argument_point`; `kernel/equality_graph.rs`: `register_blocks`;
     `kernel/primitives/memory_state.rs`: `at_point`,
     `record_memory_continuation`; `surface/proof/pure_theorems.rs`:
     `verify_kernel_standard_theorem_axiom`.
   - **The memory as an identity** (a key, a hash, or an equality between two
     reads' memories). These become the point's id, or go when the point
     names the read. `kernel/proof/fact_keys.rs`: `alpha_read_state_key`,
     `alpha_pointer_load_with_bindings`,
     `alpha_pure_function_argument_key_with_bindings`,
     `alpha_bitvector_key_with_bindings`, `alpha_proposition_key_with_bindings`;
     `kernel/proof/facts.rs`: `bitvector_equality_atom_key`;
     `kernel/proof/arithmetic_special.rs`: `bounded_term_hashes`;
     `kernel/proof/term_rewrite.rs`: `record_read`,
     `comparison_read_batch_with_algebraic`, `same_payload`;
     `kernel/proof/term_rewrite/shared_comparison.rs`: `shared_machine_operand`;
     `kernel/execution_value/storage_keys/scalar.rs`: `of`;
     `kernel/eval/memory_loads.rs`: `is_store_fact`,
     `load_variable_for_term_uncached`,
     `record_load_variable_defining_fact_with_source_and_pointer`;
     `kernel/api/contract_certification.rs`:
     `resource_contexts_definitionally_equal_with_definitions`;
     `kernel/api/contract_certification/contract_claims.rs`:
     `store_is_self_materialization`;
     `kernel/api/contract_certification/retained_syntax.rs` and
     `surface/diagnostics.rs`: `same_read_version`; `kernel/assumptions.rs`:
     `collect_memory_read_descriptor`, `loads_equal_by_bounded_state_match`,
     `generated_load_binding_matches_proposition`;
     `kernel/primitives/resource_algebra.rs`: `collect_memory_load_work_with`;
     `kernel/functions.rs`: `source_load_state_for_proposition`;
     `surface/proof/execution_planning/context.rs`:
     `registered_static_load_matches_state`,
     `registered_static_memory_load_matches_state`; `kernel/memory_history.rs`:
     `version_is_state`, `pointer_reads_one_version`, `wide_reads_share_a_version`,
     `read_is_of_a_recorded_store`; `kernel/primitives/program_point.rs`: `eq`,
     `hash`, `cmp`, `written_read_key`, `read_key_at`, `names_read_view`,
     `is_later_than`.
   - **The memory history** (derivation edges, projection sources, matching
     two states, walking recorded steps). `kernel/memory_history.rs`:
     `call_havoc_version`, `checks`, `pointer_reads_share_recorded_cell`,
     `touch_load_equality`, `touch_version_reason`,
     `memory_materializes_atomic_load`, `canonicalize_atomic_loads_deep`,
     `transport_framed_atomic_bitvector`; `kernel/reasoning/memory_resolution.rs`:
     `memory_load_terms_equal_for_fact_transport`, `loads_lack_recorded_equality`,
     `memory_has_materialized_load_from`, `copied_source_has_observable_slots`,
     `materialized_cell_source`; `kernel/assumptions.rs`:
     `load_state_and_pointer`, `pointer_read_source`, `certified_store`;
     `kernel/spec/pointer_word_cast.rs`: `checked_value`;
     `kernel/resource_tracker/mod.rs`: `at_point`, `recorded_steps_between`;
     `surface/proof_diagnostics.rs`: `capture`;
     `surface/proof/smart_execution/history_equalities.rs`:
     `try_loaded_array_frame`. In `kernel/primitives/program_point.rs` the
     indexes ask whether the point's memory is still its node's recorded view
     (`matches_indexed_view`): `joining`, `joining_points`, `index`,
     `joined_external_entry`, `recorded_touch_index`, `parameter_read_start`,
     `indexed_array_version`, `indexed_block_array_version`,
     `external_entry_read`, `external_entry_read_from_suffix`, `is_entry_read`,
     `whole_static_call_output`, `indexed_version`,
     `indexed_whole_static_store`, `names_detached_store_read`,
     `indexed_write`.
   - **Variables and substitution inside the memory** (collecting the
     variables a read's memory mentions, renaming them).
     `kernel/reasoning/substitution.rs`: `term`, `walk_pure_function_argument`,
     `collect_term_bound_variables`, `collect_call_argument_bound_variables`,
     `collect_bitvector_bound_variables`, `collect_algebraic_bound_variables`,
     `substitute_read`, `substitute_pointer_variable_in_term`,
     `substitute_pointer_variable_in_spec_point`;
     `kernel/reasoning/variable_collection.rs`:
     `collect_term_bitvector_variables`,
     `collect_algebraic_term_bitvector_variables`,
     `collect_integer_variables_seen`, `collect_machine_read_variables`,
     `collect_machine_variable`;
     `kernel/reasoning/variable_collection/retained_folds.rs`:
     `collect_argument`.
   - **Handing the memory on** (returning or storing it; the need is at their
     callers). `kernel/memory_history.rs`: `memory`;
     `kernel/primitives/cell_store.rs`: `source`;
     `kernel/primitives/integer/machine_view.rs`: `read`;
     `kernel/primitives/term_operations.rs`: `as_loaded_value`
     (`LoadedPointerView::defining_memory`); `kernel/eval/memory_loads.rs`:
     `registered_load_for_variable`, `pointer_load_origin`;
     `kernel/eval/memory_loads/read_observations.rs`: `origin_for_cell`.
   - **Diagnostics and raising** (state labels, placing a read in a recorded
     state). `surface/proof_diagnostics/render.rs`: `read_label`,
     `render_memory_history_check`, `term`, `pure_argument`;
     `surface/proof_diagnostics/render/surface.rs`: `proposition`, `term`,
     `load_at`, `pointer`, `pure_argument`;
     `surface/proof_diagnostics/render/legend.rs`: `legend_pointer`;
     `surface/proof_trace.rs`: `value`; `surface/proof/proof_object.rs`:
     `register_state_names`; `surface/proof/proof_object/trace_surface.rs`:
     `trace_pointer_pair`; `surface/proof/surface_synthesis.rs`:
     `raise_algebraic_read`, `synthesize_at_read_origin`, `raise_float_read`;
     `surface.rs`: `point_reading_load`; `kernel/primitives/program_point.rs`:
     `fmt`.
3. **Move callers off the read's memory, one at a time.** Where the read's
   memory is its point's own state, take it from the point. Where it is a view
   of that state (a substitution, a projection for one read) or a state the
   legacy walk found, decide what that information becomes, case by case:
   usually a fact, or a different point.

   Status (2026-12-03): every constructor that builds a point for a version
   selected at another node holds no memory (clicklang/click#5403,
   clicklang/click#5414). What remains are the state points (`of_state`,
   `of_fact`, `with_renamed_memory`) that carry a verified `Materialized`
   view: function-entry setup views (about 278k on the gate mdtests) and
   unfold views (about 3.5k). They wait for step 4's memory-free reads. An
   entry view holds the cells setup seeded, and each seeded cell is a read
   named at the entry point itself. Making the entry node's recorded state
   the finished setup view (tried 2026-12-03) therefore puts reads named at a
   node inside that node's own state. Any walk from a read into its point's
   memory, such as variable collection, then recurses without end, and the
   node and its state hold each other by `Arc`. Once a read term reaches no
   memory through its point (step 4), the entry node can record its finished
   setup state with no cycle. The unfold views' named cells then become facts
   at the existing point.
4. **Remove the memory from read terms.** When the accessor has no callers
   that need the term's own memory, delete the field. Every read is shape 3,
   and the legacy walk, which starts from that memory, goes with it. Then
   replace the point's `PathLink` in terms with its `ProgramPointId`, and move
   the nodes into the session's path-graph context, which the accessor reads.
   Code that got memory through the term reaches it through the context
   instead; a lookup by id is an index, so this keeps the scaling rules.
   "Step 4: the path-graph context" below is the design and the PR split.

### Step 4: the path-graph context

Written 2026-12-03, while steps 2 and 3 are in progress (one accessor for a
point's memory; `PointMemory::Snapshot` going away, a materialized view's
extra cells becoming facts at the existing point, since an unfold makes no new
point and changes no memory).

```text
Design check
- Part: Memory, program points (fast). A representation change: no new
  reasoning, search or fact. Every read stays named by the version it has.
- Why this part: every read and every walk over a path reaches a node here.
- Fast: one read, the node of a point, from the session's node table keyed
  by the point's dense index: O(1), no scan. Walks (`visit_steps_since`,
  `visit_region_steps_since`, the touch and version indexes) keep their
  hop counts and per-hop charges; each hop is one table lookup instead of
  one pointer dereference. Scaling test:
  `point_lookup_ignores_unrelated_points`, deterministic work of a read's
  memory lookup and of a one-hop walk at 4 / 64 / 1024 unrelated points in
  the table, beside the existing walk scaling tests unchanged.
- Fact-stable: reads no facts. Lowering builds the same term; only how
  the term reaches its node changes.
- Failure: none new. A lookup by an id from another session is a kernel
  bug and panics, as a stale arena id would.
```

**Where nodes are held today.** A term's `ProgramPoint` holds a `PathLink`,
an `Arc<PointNode>` and a per-link `IndexedView`. A node owns its memory, its
step log, its predecessors and its join split by `Arc`. Index entries inside
nodes (`ReadVersionPoint`, `touches::Touch`, `ArrayBlockWrite`,
`PointReadWrite`, `ExternalEntryWrites`) and the memory arena's first-occurrence
table hold `Weak<PointNode>`, and their lookups fail softly when an upgrade
fails. A node lives as long as some state or term holds a descendant.
`ProgramPointId` comes from a process-wide counter.

**Where the context lives: the verification session.** The nodes move into
one table per kernel session, a thread-local beside the memory arena
(`C_MEMORY_ARENA`), cleared by an outermost `VerificationSession::enter`,
and captured and restored with `VerificationSessionState`. The table is not
part of the proof state:

- A term outlives the proof state that built it. Facts, recorded states,
  `RecordedStates::point_names`, and a reusable session's certified function
  environment all keep terms across states and checks. They already keep
  memory arena ids under the same session contract. A proof state cannot
  own what other states and their facts keep.
- Forks share every ancestor node. Per-state ownership would copy the graph,
  or share it by `Arc` again, which is today's design.
- `Eq`, `Hash`, `Ord`, raising and printing of a term have no proof state
  at hand. The session table is reachable from all of them.

A `ProgramPointId` becomes a dense index into that table with the session's
token, like a `SharedMemory`'s `(arena, id)`. It names a node only in the
session that made it. After `restore_state`, ids made after the capture name
nothing, exactly as memory ids do; retained state holds only captured ids.
Ids are never written out (see serialization below), so they need not be
unique across sessions. They still carry no order that a decision may read.

The table owns nodes until the session ends or restores. Before 4a a node
dropped with the last state on its path, so a search branch's nodes dropped
when it was abandoned. Under the table they stay for the rest of the session,
as interned memories already do. Decided 2026-12-03 from 4a's measurement:
accept that growth, and release nothing early. A weak table was never an
option, because a term's id must always resolve. The measurement used a
release build, ran each of the 59 examples in its own process, and compared
nodes dropping as before against every node kept until its outermost session
ended:

| | nodes as before | every node kept |
| --- | --- | --- |
| peak RSS, summed over examples | 9,902 MB | 9,936 MB (+0.3%) |
| largest one-example increase | | `arena`, 341 → 359 MB (+5%) |
| wall time, all examples | 198 s | 195 s |

The examples built 173,710 nodes in all. The most built in one session was
8,607 (`bounded-pool`), and at most 474 were alive at once in any session.
`click audit raise-lower` over 1,000 mdtests in one process stayed between
260 and 320 MB either way.

**Reaching the context without a new parameter.** No parameter is threaded.
The kernel already reaches the memory arena from anywhere through its
thread-local (`SharedMemory::derivation`, `occurrence`, `read_identity`),
and the table is reached the same way. `PathLink` keeps its methods and its callers
keep their signatures. Inside, each method looks
the node up by id. A lookup returns a cloned `Arc<PointNode>`, one refcount
bump and no borrow held, because walks call back into code that can mint
points, which writes to the table. So the change stays inside
`program_point.rs`, `touches.rs` and the arena's occurrence table. Worker
O's accessor becomes one lookup: a read's point id to that node's memory.

**Forks and copies.** A node is immutable once built (`Arc::new_cyclic`, no
interior mutability). Forking a state copies its point id. Each arm appends
its own nodes, and a join's node holds both arms' ids and its split's id. A
fork copies nothing in the table. The one per-copy part of a link today is
`IndexedView`. It is held on the link because proof-local views can differ
between copies of a path. After step 3 it has nothing left to say:

- `Materialized` goes with the materialized view. Its extra cells are facts at
  the existing point, and facts fork with the proof state's persistent fact
  context, so each copy keeps its own.
- `Unverified` (a rewritten or unverified view; `ReadKey::View`) goes when
  step 3 decides what a renamed memory (`with_renamed_memory`) and an
  unverified materialization become.

A link then is its id. Step 4e does not wait for that: it replaces the link's
`Arc` with the id and keeps the view tag on the link as an interim field,
since some `Materialized` views remain until step 3 can finish. Step 3's
remaining entry and unfold views in turn wait for 4e: an entry node's
recorded state holding reads named at that node makes a cycle (node, state,
read, link, node) while a link holds its node by `Arc`, and an id breaks it.
4f deletes the tag, so 4f needs every view gone. The one producer of
`Unverified` is `with_materialized_view` with `verified` false. On the gate mdtests (2026-12-03, before
clicklang/click#5374), no `Unverified` link reached `of_state`, `of_fact`,
`with_renamed_memory` or `starting_at`. That count did not cover unverified
materializations made elsewhere, or the selected-version constructors, so
the question stays open until step 3 removes the variant. A term that carries a view tag beside its id
has the same problem as a snapshot: the tag has no Surface form, so it lasts
only until 4f.

`ReadSelection::IndexedWrite` held the selecting write's step
(`indexed_version`, `indexed_whole_static_store`). Step 4d made it a tag
holding only the write's position in its version node's own step log, counted
from the newest step; `indexed_write` reads the step from the node. A node's
log can be a batch, and every write in it is indexed with that node as its
version, so the tag needs the position, not just "the node's last step". A
read term is then a point id, a selection tag, an address and a kind. The tag
is part of the comparison key it already is (`written_read_key`) and holds no
memory. Finding the step walks at most the node's own batch.

**Serialization and expansion replay.** No kernel term is serialized.
`ProofCertificate` renders Surface tactics, and a point appears in them by
its Surface name from `RecordedStates::point_names`, which is keyed by id and
unchanged. Replay lowers those names again:

- Cold replay runs in a fresh session and mints fresh ids.
- Retained replay restores the certified environment's captured kernel
  state on that environment's thread
  (`docs/internals/testing.md`, "Retained replay"). The node table must be in
  `VerificationSessionState`, or the environment's recorded states hold ids
  that name nothing. PR 4a adds it there.
- `VerificationSession::state_entry_count` counts the table, so the existing
  test that a reusable session's checks leave nothing behind covers it.
- `Debug` of a term outside its session prints the id alone, since it has no
  node to show.

**Not in step 4.** Propositions that quote a memory beside a link (loadable
and viewable facts, `ProgramPoint::of_fact`, `SpecPoint::At`) keep their
memory field. Their link becomes an id with everything else in 4e. Step 5,
after step 4, makes them point-only.

**Pull requests.** Each one is behaviour-neutral on proofs and leaves the gate
green. 4a–4e do not depend on step 3; 4f needs it finished.

| PR | Change | Evidence |
| --- | --- | --- |
| 4a | Add the session node table. Each node is registered when built, and the table holds a strong handle (links still hold theirs). Clear it on a fresh session; capture and restore it; count it in `state_entry_count`. | Retained-node count and peak memory on `examples/` before and after; the reusable-session regression |
| 4b | Replace each `Weak<PointNode>` (index entries, arena occurrences) with an id resolved through the table, and drop the upgrade-failure paths | Gate; legacy-walk and touch scaling tests unchanged |
| 4c | Make `ProgramPointId` a dense session index with a token, and resolve ids by indexing | `point_lookup_ignores_unrelated_points` |
| 4d | Make `ReadSelection::IndexedWrite` a tag that reads its store from the node | Gate |
| 4e | `PathLink` becomes `(Option<ProgramPointId>, IndexedView)`, and nodes hold predecessor and split ids. The view tag stays until 4f. `PointMemory::OfPoint` carries its node's memory until 4f, because the process-global kernel term interner compares keys after their node's session ended or on another thread. | Gate; walk scaling tests; `an_interned_read_compares_after_its_session_ends` |
| 4f-1 | `PointMemory::OfPoint` holds its node memory's arena identity, not the memory; `seen_memory` reads the node from the session table and panics if it is missing. A read's key and a point's `Eq`, `Ord` and `Hash` come from the point alone, with no lookup. Unselected points compare by that key (id and view) instead of by memory. Unblocks F2: a state can hold reads named at its own node. | Gate; `interned_reads_compare_without_reading_the_node_table`; `an_interned_read_compares_after_its_session_ends`; fact-stability and raise-lower audits unchanged |
| 4f | Delete `PointMemory` and the link's view tag once only `OfPoint` and `Recorded` are left, so `ProgramPoint` is an id and a tag and is `Copy`. Interned keys outlive their node's session and thread (4e), so key comparison is by point id and view tag; 4f-1 made it so, and made unselected points compare by id (below). Update `docs/internals/raise-lower-principle.md` ("A read names its version point") and `docs/concepts/memory-model.md`. | Gate; `scripts/audit.sh fact-stability` unchanged |
| 4g | Reads become leaves for term walkers: a read's free variables are its address's; its point contributes none. Freshness ceilings take the read's state's remembered bound (below). | Gate; `read_variable_collection_does_not_walk_the_read_state` |
| F1 | Steps that only name cells of the state a point already views reach no new point; the state keeps its point and views the extended memory (below). | Census below; `observations_fold_into_the_point_they_observe`; `observing_call_arguments_reach_the_call_from_the_point_before_them` |
| F2 | A function proof's path starts at its entry point, before setup; setup takes no step of the function, so each of its transitions is a view of that point. Setup ends at the proof entry's binding (below). | Acceptance rows below; `entry_setup_work_per_by_value_argument_is_constant`; `mdtests/a_by_value_argument_is_read_at_the_function_entry.md` |

**Follow-ups.**

- Pointer places read through one function, `ProgramPoint::place_read_version`:
  the cell's own stored read, then `ordinary_typed_version`, then
  `entry_cell_version`, then `pointer_read_point`. Logical pointer reads
  (`symbolic_pointer_version_load`), `point_named_pointer_cell_read` and the
  raiser's spelling of a pointer place all call it, so a raised read lowers
  back to its load. Integer reads still name their version through
  `read_version` and `point_for_read`; moving them to the same function is
  the next step, alongside 4f.
- Unselected points compared by memory (`PartialEq for ProgramPoint`) until
  4f-1, which makes them compare by id and view. On the gate at 4f-1, only
  three comparisons had equal memory and different ids, one in each of the
  three tests that assert the memory rule. A census on the full gate after
  clicklang/click#5374 found this viable:
  - `eq` ran 2,995 times, almost all from `CertifiedMemoryStore.after_point`.
  - `hash` ran 15,196 times; `cmp` never ran.
  - Only 8 comparisons had equal memory and different node ids.
  - Comparing by id broke 4 tests. Three assert the memory rule and change
    with it. The fourth, `mixed_call_assembly_preserves_typed_roots_without_exports`,
    compares facts from two independent evaluations of one call, and moves
    to comparing up to point renaming.
  - Every mdtest, example and Rust import test passed.

#### 4g: reads are leaves

A program point names a place on the path, not a memory: the state a read
sees is fixed by the point, and no term walker descends into it. A read's
free variables are its address's variables; the point contributes none.
This removes the recursion that a state holding a read at its own node
would cause (P's option A, and folding an observe-only `CellObserved` step
into its predecessor).

- **Variable collection** (`variable_collection.rs`). Machine reads, load
  variables, `Term::ArrayReadPoint` and `PureFunctionArgument::ArrayRef`
  collect their address only. The connection and havoc-range modes keep
  their own walks, which stop at states and are bounded by
  `HAVOC_RANGE_HOPS`; they are unchanged. A condition that defers states
  (`DEFER_CONDITION_STATES`) still records that it met one at a read: that
  is a flag, not a variable, and the state-condition index keys on it.
- **Freshness** (`collect_read_point`). A ceiling must still exceed every
  execution variable reachable through a read, or a later allocation could
  capture one. A read contributes its point's state's remembered bound
  (`memory_execution_variable_bound`, from the per-state index
  `SHARED_MEMORY_VARIABLES`). Counting a state lets each read in it add its
  own state's bound as one entry, so the bound covers nested states; each
  state is counted once, from its derivation base by the delta. A read at a
  state whose counting is under way (`COUNTING_STATES`, a state holding a
  read at itself) adds nothing: its variables are the counts being built.
  The bound depends only on the state's content, so a fresh identity's
  number never depends on what the session verified before. That matters:
  diagnostics render an unnamed variable by its number
  (`lowering_only_variable`), and hashed variable sets iterate by it. A
  session-wide allocation mark was tried and dropped for that reason.
- **Substitution.** A read keeps its point and rewrites only its address;
  `ArrayReadPoint` and `ArrayRef` keep their point. The per-substitution
  state memo that rewrote a read's state is removed. `SpecPoint::At` and a
  thread's `success_point` still rename their memory (step 5).
- **Alpha keys.** A read's state is keyed by its point (`alpha_point_key`),
  with no binder check in its memory. Whole-state facts keep
  `alpha_retained_state_key`.

**Census** (release build, probe never pushed: every full-mode collection
run twice, with and without the read's state; 1,000 mdtests and the 57
examples that verify standalone):

| Measure | Calls | Differ |
| --- | --- | --- |
| Ceilings, stopping at states | 545,363 | 0 |
| Ceilings, full | 18,284 | 2,866 lower without the read's state |
| `fresh_binder` (api.rs) | 4 | 0 |
| `universally_close_exact` (api.rs) | 75 | 0 |
| `disjunction_split_skip` (search relevance, heuristic) | 774 | 11 |

The 2,866 lowered ceilings are why a read still reaches its state's bound
for freshness. The disjunction-split relevance test is a search heuristic;
its 11 differences change which disjunctions search splits first, not what
is proved. No exact decision in the census changed.

Decisions that change:

- **Premise selection** (`connected_condition_premises`) connects a read
  through its address only. A premise that shares a variable only with a
  cell of the read's state is no longer selected
  (`condition_component_keeps_load_address_variables`).
- **Full-mode free variables** of a read no longer include the value stored
  at its own address; connection mode still adds it.
- **Alpha keys** decide a quantified read fact without the state's variable
  index (`loaded_quantifier_without_prepared_state_matches_retained_order`
  now gets `Some(true)` where it declined).

**Step-5 debt.** Points that still carry a memory beside their link:
`SpecPoint::At` and a thread's `success_point`, which rename through
`with_renamed_memory` and keep lazy counting of the renamed snapshot; and
whole-state facts such as `MemoryLoads`, whose free variables still come
from the state's counts. Step 5 makes these point-only. A state that holds
a read at itself is not counted through that read; when P's option A
creates one, check that a state derived from it counts the read's bound.

Design check
- Part: fast (variable collection, substitution and alpha keys run in checking).
- Why this part: every step collects variables; 4g removes a walk and adds none.
- Fast: in full mode a read reads nothing beyond its address. A ceiling
  reads the point's state's entry in `SHARED_MEMORY_VARIABLES`, keyed by its
  arena id, filled once per state from its derivation base by the delta.
  Scaling tests: `read_variable_collection_does_not_walk_the_read_state` (a
  read at a state of 16/64/256/1024 stores collects the same set with the
  same work, and its ceiling covers the stores);
  `variable_collection_stops_at_a_shared_state_dag` (depth 8/16/32/64:
  collection constant, ceiling linear); and
  `variable_collection_after_a_store_costs_the_store` (16 to 1024 unrelated
  cells).
- Fact-stable: no lowering change; no facts read.
- Failure: none new.

#### F1: observations reach no point

An observation (`CellObserved`, or a `CellsSeeded` run whose source is
the state it extends, so each slot is the load of its own cell there)
changes no byte, so it is not a place on the path. A run seeded from
another state is a write and stays a point. A state
whose staged steps only name cells of the state its link views stays at
that node, and the link records the extended memory as a verified
materialized view (`IndexedView::Materialized`), as proof-only cell naming
(`with_materialized_memory_at_current_point`) already did.

- **Where.** `ProgramPoint::after` (`observed_view`): the log's newest
  entry carries a `NamedCellsOrigin` with no earlier non-naming step, whose
  memory is the log's first base, which the link views. One look at the
  log; nothing is walked. A call's effect point and exit
  (`after_call_effect`, `at_new_point`) and a loop head stay points of their
  own.
- **Completing with nothing staged.** `complete_staged_memory` stays put
  when the link views the state's memory, not only when the node recorded
  it. Before, a state that proof-only naming had viewed got an empty node
  (no steps, the view as its memory) at its next completion.
- **Readers of a predecessor's memory** that compared the node's recorded
  memory now also accept the link's view: the interface-join check and
  `pointer_read_source`'s one-store separation.
- **Reads at such a state** use the node's point-read index;
  `CellObserved` was already a no-op there. The state's memory is a
  `Snapshot` of the view, so a read sees the observed cell; nothing
  re-observes through the node's memory.

**Census** (release build, counters never pushed; base is master after 4g):

| Measure | Base | F1 |
| --- | --- | --- |
| Examples: exit status, stdout and stderr | | identical on all 58 |
| Examples: memory steps / `CellObserved` | 92,852 / 517 | 92,852 / 517 |
| Examples: nodes | 173,886 | 173,801 (4 folds; 81 empty nodes after proof-only views) |
| Examples: wall time | 202 s | 199 s |
| 1,000 mdtests, raise-lower audit: failures | 770 | 770, the same set and categories |
| 1,000 mdtests: steps / `CellObserved` / nodes | 10,426 / 82 / 44,238 | 10,426 / 82 / 44,117 |

Equal `CellObserved` counts mean no path observes a cell again through
the point. No node anywhere ends its log in a naming step other than the
five that fold, so a naming step otherwise shares its node with a write.

Design check
- Part: fast (state transitions run in checking).
- Why this part: every completed step decides whether it makes a node; F1
  makes fewer and adds no walk.
- Fast: `observed_view` reads the new log's newest entry and compares
  arena ids; `matches_indexed_view` is one comparison. Scaling test:
  `observations_fold_into_the_point_they_observe` (16/64/256 observed
  cells: the point stays the store's, and one more observation costs the
  same work).
- Fact-stable: no lowering change; no facts read.
- Failure: none new.

#### F2: function entry setup is the entry point's

A standalone function proof builds its entry state before the function's
first step: globals, the construction result's storage, an input object
for each by-value argument (`program_function_input_objects_state`), the
loadable cells and the access-resource cells. Before F2 the by-value input
objects were built on a path of their own (`ProgramPoint::starting_at` an
empty memory), and `begin_function_entry_memory` then started the proof's
path afresh at the function entry, so every read setup made, such as an
input field read in `requires`, was named at a point on no path any state
stands on. The raiser could not spell it (Worker Q's census: 71 rows, all
by-value arguments).

- **Where.** `initial_call_state` starts at the entry point
  (`ExecutionState::begin_function_entry_setup`), and its link carries
  `EntrySetup::Open`. While setup is open, every transition from the link
  (`PathLink::after` and `after_with_index`) installs the memory it
  produced as a view of the entry point (`with_entry_view`), as
  `with_function_entry_memory` already did for the loadable cells. Setup
  names the entry's contents, so it reaches no point.
- **Where setup ends.** At the proof entry's binding
  (`program_function_entry_state` with `ProofEntry`): the state it binds
  from closes setup first, so copying each by-value input into the body's
  parameter object is the body's first point. The copy is a step: a later
  read of the parameter object finds its value through that step's store,
  as it did before F2. Folding the copy into an entry view lost that store
  and turned three passing mdtests to failures
  (`a_by_value_struct_parameter_is_one_value_in_its_own_proof`,
  `marked_entry_range_separation_through_calls`, `struct_conditional_value`).
  Reusing the input object as the parameter, so there is no copy, broke the
  two the copy exists for: the parameter object's lifetime ends at return
  while the contract reads the input after it
  (`struct_wide_integer_arrays`, `by_value_parameter_entry_range_separation`).
- **What names what.** `requires p.a` and `old(p.a)` read the input object
  at the entry point: one read. `p.a` at `statement(0).entry` reads the
  body's parameter object at the copy's point, equal to the input by the
  copy's store (`mdtests/a_by_value_argument_is_read_at_the_function_entry.md`).
  No `old(...)` changes meaning: it still reads the input object at the
  function entry.
- **Leaks.** The flag is set only by `begin_function_entry_setup`, and each
  view it produces asserts its point is a function entry with no
  predecessor and no steps. `CheckedFunctionEntry::construct` asserts the
  body's entry state has left setup.
- **What the entry point records.** Its node is built once more, under the
  same identity, from the memory after the globals and string literals are
  initialized (`record_function_entry_memory`), so a read named at the
  entry point reads their contents. The input objects and loadable cells
  come after: each holds its own read at the entry point, and a recorded
  memory holding one resolves that read to itself without end (a cell run
  of a union input, `struct_union_by_value_copy`). Recording the memory at
  setup's start instead left every string literal and constant table
  unread (24 mdtests).
- **Counting.** The entry point's recorded memory holds no read at itself;
  setup's self-reads stand in views, which count the entry's own fixed
  memory's bound. No pinned self-bound entry is needed.

Q's 77 rows (master 13acb454) are all raised; none stays `unraised`. Of the
50 matched by fact text, 14 round-trip, 32 lower to the other polarity, 2
differ and 2 do not lower. The new `differs` rows show a raiser gap that
the unraised rows hid: a read of the input object, at a point inside the
body, is spelled by the parameter's name, which there names the body's
parameter object.

Over the repository (release audits against master c1b4e2d40f), raise-lower
failures fall from 5218 to 5210 (unraised 3164 to 3126, polarity 294 to
325, differs 1354 to 1352, unlowered 410 to 411); fact-stability stays at
855 failing, and every proof container keeps its verdict. Files that gain
failing rows (`aggregate_parameter_pointee_contract`,
`aggregate_parameter_pointee_resource`,
`authority_ordinary_exit_aggregate_parameter_pointee`, 3 each) gain them
in the same class: input-object reads now raised by the parameter's name.
Master's 19 rows unraised as "the recorded state at its point selects
another version" are unchanged: adjacent selectors share a point id and
the recorded states keep only the last name (Worker I's point-naming
follow-up). The test that
pinned the old unraised row of `by_value_parameter_entry_range_separation`
(`an_unspelled_memory_range_bound_is_named_as_the_reason`) is removed: that
row now raises, and differs by the gap above; no fixture produces its
reason any more.

The original `cstr_at_fold_refuses_a_wrong_length` (one owned range)
failed with an earlier dynamic body-dependency refusal after clicklang/click#5286: its
fold reads a prefix of a range the function received in setup. With setup
at the entry point it fails with its body fact again
(`mdtests/cstr_at_fold_refuses_a_wrong_length_inside_one_owned_range.md`).

Design check
- Part: fast (state transitions during entry setup run in checking).
- Why this part: setup transitions decide whether they make a node; F2
  makes none during setup and adds no walk.
- Fast: `entry_setup_view` reads the link's flag; `with_entry_view` looks
  up the entry node once. Scaling test:
  `entry_setup_work_per_by_value_argument_is_constant` (nightly; the
  "function entry setup" operation's work at 1/8/64 by-value arguments:
  803, 1260, 5165, linear). The whole verification of such a function grows
  faster per argument, on master as on F2; that cost is outside setup.
- Fact-stable: no lowering change; no facts read.
- Failure: none new.

A read's cell is an address, and an address can hold reads (a loaded pointer
base); those inner reads move by the same steps.

Acceptance case from the Rust slices work (`design/rust-slice-values.md`,
step 3c-i): after `let view = whole(bytes);`, the proof's
`have at(statement(0).exit, view[0]) == bytes[0];` is not proved, because
`view[0]` reads through the call result's data pointer, which has no point,
while `bytes[0]` is named at the entry point
(`tests/fixtures/rust-verification/slice-returns`,
`charon_slice_returns_are_one_slice`). When it closes, drop the limit from
`design/rust-slice-values.md` and `docs/reference/rust.md`.

Tests whose subject is the legacy walk or memory-named naming are deleted
rather than kept: they pin the behaviour this plan removes. The first batch
went with this revision.

Earlier stage list, kept for its findings (the 2026-11-23 attempts and the
stage 1 census) but superseded by the steps above:


The migration has three stages, in this order:

1. **A point everywhere.** Every read and every point carries its place on a
   path. No new names: a read keeps its legacy selection, and so its memory
   identity, until stage 2 moves it.
2. **Reasoning on points.** P1, P2 and the coverage slices below move names
   and relations from snapshots to points.
3. **No snapshots.** The legacy walk and `ReadKey::Memory` are deleted.
   Done: every read is named by a version. `ReadSelection::Legacy` became
   `Unselected`, the point a state stands at before a read selects its
   version, and a read the index names no version for is named at that
   point itself (`for_exact_read`). `ReadKey::Memory` and the branches that
   related memory-named reads to their projection sources are gone. The
   address-keyed load access-width table is gone too: each read's producer
   records its width keyed by the read (`record_read_access_width`), a
   reader takes the read (`load_term_access_width_at`), and a read no
   producer recorded, or a question that names no read, takes the
   conservative width.

#### Why points come first

Stage 2 cannot run ahead of stage 1. Tried on 2026-11-23 (local branches
`codex/p1-comparison-identity`, `codex/p1-naming-bisect`):

- **Logical integer reads named by the point walk.** 19 of the 20 example
  failures came from this change alone (bisected per producer). Each traced
  failure was a mixed name: the logical read took a point name while another
  producer built a read of the same cell from a bare memory. In `cpp-stack`
  it was the scalar local refreshed after a call
  (`refresh_scalar_local_binding`); naming it by point fixed the example. In
  `with_restore` both integer reads shared a point, but the pointer loaded
  from `guard.p` was still memory-named, so its address could not meet
  `&value` (`design/loads.md` steps 1 and 2).
- **C reads and store equations named by point.** No example changed, and
  legacy-walk queries on `examples/` fell 0.3% (84,117 to 83,877). Most reads
  had no point to select from.
- **Array arguments by a block walk over points.** Every array argument that
  reached the legacy walk in `rbtree_model` started from a point with no
  path, so there was nothing to walk.

A census of points built without a path, over the 57 examples that verify
standalone (local branch `codex/pathless-census`):

| Built without a path | Calls | Sites |
| --- | --- | --- |
| `ProgramPoint::at(memory)` (now `ProgramPoint::unplaced`) | 88,406 | 45 |
| read terms named at such a point | 43,090 | 28 |
| `ExecutionState::program_point()` with no path | 999 | 7 |

Execution and proof states nearly always have their path. Pathless points are
built inside the kernel, by functions handed a `SharedMemory` that wrap it in
`ProgramPoint::at`. The largest:

| Site | Calls | Owner |
| --- | --- | --- |
| `pointer_load_identity` (`eval/memory_loads.rs`) | 31,308 | `design/loads.md` steps 1 and 2 (removed) |
| `canonical_form_of_load`, 26 callers | 13,404 | this design |
| `SymbolicMemory::symbolic_int32_load` | 9,020 | this design |
| `read_observations::record` | 7,652 | this design |
| the legacy walk's own results (`resource_tracker`) | 8,676 | goes with the walk |

#### Stage 1: a point everywhere

A read named by the legacy walk is identified by an older memory snapshot,
and the walk that found it is what knew where on the path that snapshot sits.
Naming the read at that place instead is stage 2's renaming. Stage 1
attaches only the **read site**: the point the read was made at.

- Done: `ReadSelection::Legacy` no longer carries a place. The interim
  places (`LegacyPlace::TrueAt`, `WalkedFrom`, `Unplaced`) and their
  constructors `ProgramPoint::viewing`, `walked` and `read_at` are gone:
  every production read is made at a state's own point or at a version the
  touch index names. `ProgramPoint::read_site()` is the point's own path.
- A point with no place is built only by `ProgramPoint::unplaced`, whose
  production uses `build_support/read_construction.rs` holds to a shrinking
  count; it is removed when the count reaches zero. The walk's memory gets a
  true place only when reads are named by the point walk (stage 2).
- The site is no part of identity: legacy points compare and hash by memory,
  and the point's own path stays empty, so code that branches on
  `ProgramPoint::id()` or `has_certified_read_view()` is unaffected. No term
  changes, so no proof changes.
- Each producer that builds a read from a memory passes its caller's point as
  the site. The site must be where the read is made: a cell run records the
  point of the copy that created it, not the point where a cell is later
  looked up, which could be after the source cell changed.
- Stage 2 selects a read's version by walking from its site
  (`resource_tracker::cell_version_on_path`).

Progress, counted by a local census of legacy read terms built with no read
site over the 57 examples that verify standalone:

| After | Siteless legacy reads |
| --- | --- |
| master before stage 1 | 42,023 |
| clicklang/click#4066: the legacy walk, canonicalization, symbolic and canonical loads, store equations, surface probes | 13,082 |
| clicklang/click#4070: substitution, exact selection of a pathless point | 11,015 |
| clicklang/click#4071: resource cell runs | 8,232 |
| clicklang/click#4072 (`design/loads.md` step 2): pointer loads on `Load` | 8,223 |

What remains:

| Producer | Reads | Next |
| --- | --- | --- |
| integer reads of pointer cells from a memory (`Pointer::canonical_read`, `canonical_loaded_value`, `version_read_value`, `symbolic_pointer_load`, `logical_pointer_read_term`) | ~5,560 | `loaded_value_at` records the site (`design/loads.md` step 2 follow-up); their callers now pass a point where one is in reach (`design/loads.md` step 6 lists those that have none) |
| exact-cell and canonical rebuilds of reads that arrived without a site | ~1,800 | fall as their inputs gain sites |

#### Stage 2: reasoning on points

0. **P0** (done). One constructor and the construction ratchet.
1. **P1.** Route producers to one selector, `read_version` then the point
   walk, together, one producer class per commit. Exit: both harnesses pass,
   legacy-walk work on `examples/` does not rise, and the mixed-name census
   does not rise. The logical-read walk and the scalar-local refresh move
   together.
2. **P2.** Add the hop when a failing proof needs it, with a scaling test.
   The `dfs` and `bounded_pool` frame steps are its regressions.
3. **Relating reads through equal addresses.** `with_restore` relates two
   reads at one point through `guard.p == &value`. Check that point-named
   reads get this from the equality graph's address congruence once pointer
   loads are point-named; P3's assumption that only memory-named reads need
   such edges is unconfirmed until then.
4. **Coverage slices.** The caller-storage suffix version, then loaded-pointer
   and heap storage, as `read_version` entries. Exit per slice: the harnesses
   pass and the `click audit legacy-walk` count falls.

#### Stage 3: no snapshots

Delete the walk and `ReadKey::Memory` when no producer reaches them on the
corpus.

## Open questions

- P1 step 1 keeps cached values ahead of point versions. A cached value can
  outlive its point version only by being carried, which is the point of R1,
  but raising must still name it. Check that every cached read still raises to
  `at(point, place)` or `exact` (`design/exact-reads.md`).
- Whether P2's hop should also cross a loop footprint, which the naming walk
  never does (`raise-lower-principle.md`: a loop havoc keeps two names). The
  conservative answer is no: keep loop frames explicit.
