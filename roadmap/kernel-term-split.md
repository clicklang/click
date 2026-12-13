# Migrate off `OldMachineTerm`

Soundness: soundness-adjacent. No false acceptance is known on master. The
migration has produced one: a heap `long` read through a `long long *` at a
computed `uint32` index verified. It was fixed in #6967; the regression is
`mdtests/a_heap_long_written_at_a_computed_index_read_through_a_long_long_pointer_is_refused.md`.
The cause was two root spellings of one `uint32 → uint64` conversion, so a
store and a read of one address had different identities, and
`HeapEffectiveTypes::class_at` keys on the exact `Address`. Both conditions
still exist (see [Hazards](#hazards)). A migration step that gives one value
two identities can therefore turn into a false acceptance, not just a refusal.

`SurfaceTerm` represents source expressions. `KernelTerm` is the typed,
immutable, interned expression DAG used by evaluation, storage, checking,
rewriting, and raising. `OldConditionTerm` is gone. `OldMachineTerm`, the
owned tree of "written words" for machine integers, plus its compatibility
paths, is the remaining migration. This item is the complete handoff for it,
written when the multi-agent effort paused on 2026-12-13 (master
`3a8b47f934`).

## Status

Metric: `git grep -c OldMachineTerm origin/master -- src`, summed.

| Date | References | Files |
|---|---|---|
| Start of deletion-driven phase (2026-12-13 02:26 UTC) | 16,855 | — |
| 2026-12-13 16:26 UTC (`3a8b47f934`) | 8,722 | 478 |

Other counters on `3a8b47f934`: 313 `TODO(M5-delete)` markers;
`collect_bitvector_carriers` 36 references; `TermRewrite::bits` at
`src/kernel/proof/term_rewrite.rs:10262`.

References by area:

| Area | Refs | Previous owner |
|---|---|---|
| `src/kernel/primitives/kernel_term/**` | 838 | X |
| `src/surface/**` | 845 | U (code), C/D (tests) |
| `src/kernel/eval/**` (incl. `memory_loads`) | 555 | A, Y (`memory_loads`) |
| `proof/term_rewrite.rs` + `term_rewrite/**` | 663 | V2 |
| `proof/equality_rewrite.rs` + `equality_rewrite/**` | 375 | V2 |
| `reasoning/substitution.rs` | 277 | T |
| `assumptions.rs` | 243 | T |
| `machine_integer/**` | 235 | S2 |
| `spec.rs` + `spec/**` | 236 | A |
| `memory_history.rs` + `memory_history/**` | 246 | Y |
| `primitives/descriptor_values.rs` | 189 | S2 |
| `primitives/integer.rs` + `integer/**` | 282 | S2 |
| `primitives/term_operations.rs` + `term_operations/**` | 194 | A (X for producers) |
| `assumptions/proposition_reasoning.rs` | 142 | T |
| `equality_graph.rs` + `equality_graph/**` | 158 | W2 |
| `execution_value.rs` + `execution_value/**` | 153 | B |
| `functions.rs` + `functions/**` | 102 | T |
| `reasoning/variable_collection.rs` | 90 | T |
| `assumptions/condition_reasoning/**` | 88 | Z |
| `api.rs` + `api/**` | 88 | B |
| `primitives.rs` | 87 | X |
| `primitives/memory_state.rs` | 60 | Y |
| `kernel/tests/**` | 120 | C |
| `src/scaling_tests/**` | 1,367 | D, C, T |

The owner letters name the agents whose notes are summarized here. Use them
only to find the notes' terminology in TODO markers
(`TODO(M5-delete): <owner>`); they carry no other meaning now.

## Rules

These come from `AGENTS.md`/`CLAUDE.md` and the design docs. Every step below
was planned against them.

- **Delete, don't twin.** Remove the old path; never add a parallel root
  version beside it. Constructors mid-migration take
  `MachineOperandView::{Shared(&KernelTerm), Old(&OldMachineTerm)}` and split
  by variant in exactly one place. The `Old` arm is what gets deleted.
- **No trials, fallbacks, or silent declines.** Never write "try the root,
  else the written word". `KernelTermImport::machine_arithmetic(..).unwrap_or_else(|| written_machine_operand(..))`
  is the pattern being removed.
- **Construct, don't produce-then-check.** No exporting a root to a word to
  re-import it, and no re-validating what the same session built. Each
  `KernelTermExport::machine` round trip is an export (counted by
  `KernelTermExport::machine_export_count()` in tests) and usually a second
  identity (a `WrittenMachine` wrapper root beside the producer root).
- **Fact-stable lowering.** A term may depend on program state and held
  resources, never on facts. Check with `scripts/audit.sh fact-stability`.
- **Raise-lower.** Every kernel fact raises to a Surface AST that lowers back
  to it. A new node ships with its Surface form.
- **Linear scaling.** Never loosen a scaling bound. A root path that costs
  more than the old path is a defect to fix. (One explained exception: the
  root path in `decide_bitvector_equality_shallow_views` costs 8 more
  constant units because it counts `intern_shared_machine` lookups that the
  old `intern_typed_machine` path did without counting.)
- **Mark what can't move yet** with `// TODO(M5-delete): <owner or blocker>; <why>`.
  `test_terms::old_word(&root)` is the sanctioned test-only bridge; the grep
  metric doesn't count it, so always pair it with a TODO.
- **API owner converts callers.** Whoever changes a function's signature
  updates its mechanical callers in every file, wrapping with
  `MachineOperandView::Old(&x)` where needed.
- **Oracle tests.** A small parity set becomes fixed root goldens. A large
  parity sweep is deleted along with the written path it compared against.
  Add no new parity tests.
- **Never weaken a test to get past a migration step.** Fix the comparison
  only when the test compares the wrong identity (see
  [identity](#identity-rules)).

## Working notes

- The build container has about 14–15 GB of RAM and 4 cores. Run one cargo
  build at a time. Use `CARGO_INCREMENTAL=0 RUST_MIN_STACK=8388608
  CARGO_BUILD_JOBS=2` (1 if memory is tight), and `cargo nextest run
  --build-jobs 2` (`-j` sets test threads, not build jobs).
- `cargo nextest run --lib --features fast-gate` is the local gate (about
  10,000 tests, 13–16 minutes). About 97 `cpp_import`/`libcxx_*`/`rust_import`
  tests fail in containers without the pinned exporters; that is
  environmental.
- The fast gate does not compile some `src/scaling_tests/` include files.
  Also run `cargo check --lib --tests` (or `cargo test --lib --no-run`)
  without features.
- `cargo fmt` skips `src/scaling_tests/`; run `rustfmt --edition 2024 --check`
  on those files, as CI does.
- One mdtest: `MDTEST_FILTER=<name> cargo nextest run --lib --features
  fast-gate -E 'test(=gate_tests::mdtests::mdtests)'`.
- To find live callers of an old path, add a `#[track_caller]` probe that
  appends the caller `Location` to a file. Kernel source may not read
  environment variables (lint `kernel_source_reads_no_environment_variable`);
  the existing census probe keeps its I/O in `src/omt_census.rs`, keyed by
  `CLICK_WM_PROBE`. Never run nextest `--no-capture` on the whole suite.
- `scripts/check.sh` modifies the tracked
  `scripts/__pycache__/nightly-report.cpython-313.pyc`; restore it before
  committing.
- `term_rewrite.rs` is about 14,000 lines. Re-grep line numbers after every
  scripted edit. All line numbers below are from `3a8b47f934` unless stated.
- When a branch conflicts with master, merge master in and keep master's
  root-form side of test hunks. The deleted test
  `rootless_integer_conversions_rewrite_from_their_producer_roots` tends to
  reappear in merges; keep it deleted.

## Milestone 2: delete the `TermRewrite` old engine

M2 deletes `TermRewrite::bits(&OldMachineTerm) -> OldMachineTerm` and
`collect_bitvector_carriers`, the old rewrite engine and its carrier
collector. Do these steps in order.

### Step 1: IntegerToMachine over an opaque Integer is a shared operand

Branch `claude/sweet-turing-3up42e` at `08f5133703` holds the one-line change.

- `src/kernel/primitives/kernel_term.rs` ~1047, in the `shared_machine_operand`
  computation: change `KernelTermNode::IntegerToMachine { .. } =>
  !opaque_observation_boundary` to `true`. The exclusion was transitional;
  its comment at ~928 says so.
- Why this option: keying the node by its observation identity instead
  would add a second identity family, which is what this migration removes.
- Three tests assert the old exclusion and must be inverted to assert one
  shared root (`from_shared` is `Some`, `retain` works):
  - `kernel::primitives::kernel_term::tests::integer_conversion_observations_keep_unmigrated_payloads_outside_the_fragment` (kernel_term.rs:3358)
  - `kernel::machine_integer::comparison::narrow_promotion_keeps_the_opaque_integer_conversion_producer` (comparison.rs:2294)
  - `comparing_conversions_of_a_read_reuses_the_native_operand` (`src/scaling_tests/kernel/machine_integer/comparison/borrowed_comparison_tests.rs:28`)
- Then remove `opaque_observation_boundary` if nothing else uses it (check
  kernel_term.rs ~712 and ~932–1003).
- With the branch, a full lib run passed 10,415 and failed exactly those 3.
- Acceptance: the gate passes, and the probe branch
  `claude/omt-predicate-machine-probe` no longer panics on
  `MDTEST_FILTER=compare_integer_conversions_of_a_read`
  (`have to_uint32(to_integer(p[0])) == to_uint32(to_integer(p[0]))`).
  Before the flip it panics "shared operand fragment" in
  `MachineOperandView::retain` (`integer/machine_view.rs` ~1449), called from
  `order_reasoning::shared_bitvector_equality_cancellation`.

### Step 2: the importer must not export leaves

`KernelTermImport::machine` in `WrittenOperatorImport::Machine` mode calls
`KernelTermExport::machine` on leaves inside `import_written_operator`
(`kernel_term/written_unary.rs` ~169). Build the leaf roots directly; the
importer already holds typed leaves (literal, variable, read, retained root).

On the probe branch, these tests show nonzero export counts (expected 0):

| Test | Exports |
|---|---|
| `descriptor_values::protocol_value_tests::a_stored_comparison_reuses_its_conditional_operand_without_exports` | 3 |
| `equality_rewrite::closed_word32_tests::scaling_tests::selected_word32_literal_comparisons_ignore_unrelated_facts` | 3 |
| `..._scale_with_selected_source` (same module) | 24 |
| `term_rewrite::shared_comparison::tests::shared_integer_conversions_preserve_carriers_and_equality_authority` | 30 |
| `proposition_reasoning::shared_wide_order_evidence_tests::wide_order_evidence_connects_mixed_load_syntax_only_at_its_registered_variable` | 6 |

Two scaling regressions on the probe branch are probably the same eager
exports: `spec::compound_conditional_tests::scaling_tests::compound_guard_construction_and_native_output_scale_linearly`
(work 216 at size 16) and `tests::memory_dag_tests::scaling_tests::preliminary_byte_gap_uses_only_stated_endpoint_order`
(220 vs baseline 187). Don't loosen them; they must come back once exports
are gone.

### Step 3: switch `machine_predicate_operand` to `machine()`

`fn machine_predicate_operand` (`primitives/descriptor_values.rs` ~3030) is
the largest remaining producer of `WrittenMachine` roots: about 160k of 312k
corpus census hits. Its Old arm calls
`KernelTerm::written_machine_operand(format, written)`. Replace it with
`KernelTermImport::for_exact_field_inputs().machine(format, written)`.

- Keep its Int128 `AlgebraicMatch` special arm until the switch;
  `machine()` handles `Match`, but removing the arm alone breaks
  `term_rewrite::retained_matches::tests::written_match_comparisons_admit_both_wide_field_carriers`.
- After steps 1 and 2, the remaining probe failures are identity and
  written-form assertions:
  - `descriptor_values::protocol_value_tests::stored_machine_comparison_preserves_cast_spelling_and_carriers`
    (`Int64From32` roots differ) and
    `surface_synthesis::tests::ordinary_entry_cell_read_round_trips_after_overwrite`
    (read root id differs). Check whether they compare producer identities
    where they should compare observations (see [identity](#identity-rules))
    before touching the importer.
  - `surface::checking::normalization::tests::written_word_comparisons_decide_to_their_fixed_values`
    and `surface_synthesis::tests::a_written_narrow_boolean_cast_raises_its_selected_guard`
    assert the written form. Make them root goldens or delete them with a
    structural reason.
- If `MachineOperandView::try_retain` (machine_view.rs ~1452) still refuses
  after step 1, admit the root through `from_shared`; don't add a fallback.
- Then the Int32 written-word comparison builder (descriptor_values.rs ~2700,
  `written_arithmetic_operand(..).unwrap_or_else(|| machine_predicate_operand(..))`)
  can use `machine()` alone. A probe of the non-Int32 branch of
  `shared_machine_comparison` found 7,139/7,139 identical roots between the
  walk and `machine()`; re-probe the Int32 site before switching.
- `written_machine_comparison` (descriptor_values.rs ~2480) uses the walk
  with `wide_equality=true`, which calls `remember_arithmetic_root` as a
  side effect. Treat it separately.

### Step 4: remaining producer sites

Use `KernelTermImport::machine` or a direct typed root, never a
`written_machine_operand` fallback:

- `term_shape` `build_raw` (~255).
- `term_operations` `node32` (~1156) and `word32_compare_views` (~322).
- `kernel_term.rs` ~2541 and ~2555; `matches.rs` ~349.
- `machine::wrap_exact` callers, all starting from an old word:
  `KernelMachineLiteral::value_at` (`kernel_term/machine.rs` ~964),
  `KernelTerm::imported_scalar_as_native` (kernel_term.rs ~2860), and tests
  (machine.rs ~1975/2063/2107/2130, boolean.rs ~1485). Then delete
  `wrap_exact`. Its replacement `wrap_root` (#6964) is just above it.
- `RetainedWord<BITS>::from_exact_root` (descriptor_values.rs ~131) refuses
  a root-built int32 `MemoryLoad`: it admits a load only when
  `root.selected_read_load().is_some()`, which reads the old `MachineLeaf::Old`
  cache (`kernel_term/reads.rs` ~229). Admitting
  `root.owned_integer_read().is_some()` in the generic version passed every
  test tried. `RetainedWord64::from_exact_root` (~885) needs its own arm via
  `from_read`, which rejects `IndexedWrite` points without a read version.
  Check every format. Regression waiting on this:
  `resource_read_collection_scales_with_selected_arguments`
  (`src/scaling_tests/kernel/proof/term_rewrite/tests.rs` ~2359).

### Step 5: float conditionals are typed roots

Branch `claude/float-if-root` at `f40e83929b` (546/547 affected tests pass; do
not merge as is).

- `kernel_term/float/arithmetic.rs`: `KernelTermImport::float` gains
  `Task::If(ProgramType, &StoredConditionTerm)`. An old float `If` becomes
  `KernelTerm::conditional_raw(KernelType::Program(ty), [stored_condition(cond), then, else])`
  instead of an opaque written payload. `KernelTermExport::float_machine`
  gains the matching task. `leaf_constant_bits` folds an `If` with a
  `BoolLiteral` guard.
- `reasoning/variable_collection.rs` `collect_float_scope_summary` gains an
  `If` arm.
- Failing test: `storage_contract_tests::opaque_float_storage_keys_keep_the_selected_conditional_read`
  (~235, `read_point.is_exact_read() == exact`). Two float selections that
  differ only in exact vs indexed read point intern to one node, because
  `KernelTermNode::FloatRead(KernelMemoryRead)` has no selected-site point
  (integer `MemoryLoad` has `written_point`).
- **Decided fix:** `FloatRead` carries the selected point, mirroring
  `MemoryLoad::written_point`: constructor, accessors, interning key,
  raise/export (`kernel_term/float/read.rs` and `KernelTermNode`). The point
  comes from the source read site, never from facts. Relaxing the test is
  ruled out.
- Then remove the float `bits()` callers: `term_rewrite.rs` `fn float_word`
  (~10141; the `FloatOperandView::Native` path recurses through `If` arms at
  ~10210/10213 and falls back to `self.bits(source)` at ~10216; a
  `FloatConvert` arm at ~10242), and `term_rewrite/shared_comparison.rs:357`
  (`FloatConvert` does `written_operand()` → `bits()` → re-import; rewrite
  the operand root and fold with `fold_numeric_conversion`).
  `term_rewrite.rs` ~8958 follows once `float_word` returns a root.

### Step 6: pointer element counts are roots

Branch `claude/a-pr14` at `259e0ab6` ("Store wide pointer counts as roots"),
on top of #6963. 2,803 targeted tests pass; the full mdtest corpus passed
only on an earlier revision. **Merge master first**: #6967 changed the
wide-offset and canonical paths, so expect conflicts in `memory_history.rs`
and `kernel_term/pointers/written.rs`; keep #6967's wide-offset code.

- `MachineComponent` is `{ term: KernelTerm }`; `MachineComponent::element_count(view)`
  imports through `retained_machine_operand(UInt64, count)`, and an old
  `PureApplicationCount` becomes `KernelTerm::application_count`.
  `Pointer::element_count() -> Option<&KernelTerm>` replaces
  `written_element_count`. `try_written` and `borrowed_application_count` are
  gone from export paths.
- The count closures of `try_map_pointers`, `map_pointers`, `map_addresses`
  and `map_element_count` (`primitives.rs`) take and return `&KernelTerm`.
- `PointerMetadata::ElementCount` carries `&KernelTerm` with a manual `Ord`
  through `storage_key_order`, with a fast path for literals and variables
  to keep the subslice-registry scaling test at work ≤ 1. Ord and Hash on
  root-keyed metadata must match `scalar_storage_key` order, or
  `storage_contract` and subslice scaling tests fail in confusing ways.
- `memory_history.rs` `count_through_written` stays as an explicit
  export/import bridge marked `TODO(M5-delete): Y`; it is replaced with
  `canonical_root` (Fused stage) when the canonical-term callers convert
  ([memory](#memory-history-loads-and-canonicalization)).
- `term_rewrite.rs` ~10448 on the branch exports a count root back to a
  word (`KernelTermExport::machine(count).ok()`, `TODO(M5-delete): A`);
  make its consumer take the root.

### Step 7: census, consumer-arm deletion, and the engine

1. Rerun the census (`#[track_caller]` on the `KernelTerm::from_written_word_input`
   builders plus `crate::omt_census::wm_probe`). Census at the pause, by
   `WrittenWordSlot` kind (corpus / unit hits): Read 115,074 / 56,750;
   MixedCall 51,058 / 9,785; Compound 37,140 / 25,225; BoolCast 3,140 / 705;
   Address 3,002 / 5,005; Call 275 / 2,877; IntegerConversion 87 / 1,214;
   Leaf 0 / 373; Count 0 / 23; Binary 0 / 5; Produced, WordCall,
   FloatArithmetic 0 / 0.
2. Delete the written-leaf consumer arms that reach zero, each with a
   structural reason: `shared_comparison.rs` ~462 and ~696 (~677 is never
   hit), and the `collect_bitvector_carriers` callers at `term_rewrite.rs`
   ~183, ~239, ~1291, ~1305, ~1307, ~1405, ~2175 (element counts, after
   step 6) and ~1802, ~4784, ~7623.
3. Delete the test-only `WrittenWordSlot` kinds Leaf, Count and Binary and
   the zero-hit Produced, WordCall and FloatArithmetic arms.
4. `KernelMatch`: once no producer builds `OldMachineTerm::AlgebraicMatch`,
   delete it, `AlgebraicBitvectorMatchArm`, and `term_rewrite.rs` ~7302 (arm
   bodies) and ~7413 (`substitute_written_machine_match`) in one PR.
   `from_written_word`'s `AlgebraicMatch` arm is a consumer and goes too.
5. One PR deletes `bits()` and its body (~10262 to ~10780),
   `collect_bitvector_carriers`, `written_word()` (~311),
   the `cfg(test)` helpers `written_source_root` / `written_replacement_root`
   (~60/77/85), and every `TODO(M5-delete)` whose blocker is gone. The `bits()`
   callers at ~6728, ~9068 and ~9646 were never hit in the gate. Test oracles
   of the form `TermRewrite::...bits(&native)` (`shared_comparison` tests
   ~1482–2034, `term_rewrite` ~11585, ~13825–14089) become root goldens or
   are deleted.
6. Then delete the remaining old-taking APIs: `ProgramValue::from_written_bool`,
   `KernelTermImport::boolean_word_match`, `KernelFloatType::value`. Keep
   `addresses.rs` ~986 and `Pointer::map_addresses`' count callback until
   step 6 lands.

M2 acceptance: `git grep -n 'fn bits(' -- src/kernel/proof/term_rewrite.rs`
and `git grep -c collect_bitvector_carriers -- src` are empty, and the gate,
scaling tests and fact-stability audit pass.

## Remaining work by area

Each area is done when
`git grep -c -E 'OldMachineTerm|\.old_form\(\)|export_written_word' -- <paths>`
returns 0.

### Equality rewrite

The old engine is `equality_rewrite.rs` `rewrite_term` (~1572),
`rewrite_term_at` (~1582) and `rewrite_term_as` (~1595).

- The only live entry is `written_leaf_rewrite_for` (~40, called ~54; about
  362 gate hits): the old-leaf callback that `equality_rewrite::shared::rewrite`
  invokes on `WrittenMachine` leaves. It dies when step 3 makes those leaves
  roots.
- The Bool and Float `rewrite_term(old_form)` arms and the overflow-operand
  `rewrite_term` are never hit in the gate; delete them with the engine.
- End state: `shared::rewrite` takes no old callback; `rewrite_term*` and the
  old arm of `cited_source_root` are deleted.
- The `collect_stored_program_carriers` `old_form` fallback (#6930) is live
  (about 7,214 rootless hits). Keep it until stored program values always
  carry roots.

### Machine integers and stored values

- Not started: `SharedMachineIntegerTerm::intern(ty, Old)` / `index`
  (`integer.rs`, coordinate with index roots); `SharedIntegerRangeEndpoint::intern(Old)`;
  `value_from_term` (`machine_integer.rs` ~647); `OldMachineTerm::sign_cast32`;
  `term_width` taking `&OldMachineTerm` (two `TODO(M5-delete)` sites in
  `equality_graph/narrow_tests.rs` wait on it).
- `IntegerTerm::from_machine(ty, MachineOperandView)` is `view.observe(ty)`
  (#6965). The written body is `IntegerTerm::from_written_machine` (integer.rs
  ~3474); `MachineOperandView::observe`'s Old arm (machine_view.rs ~2006)
  calls it. Delete both once callers pass roots.
- **Single identity family.** Delete `intern_native_identity` and the whole
  native `MachineIntegerKey` family in one PR so the shared key family is
  the only identity, with no mixed state. A probe found the native and
  shared keys agreed on 0 of 27,147 cases. This needs a
  [verifier-design](../.agents/skills/verifier-design/SKILL.md) check.
- `RetainedWord64::from_operator_result` (descriptor_values.rs ~946) should
  admit a `FloatConvert` root whose destination equals `FORMAT`, with one
  identity with the written `c_float64_to_uint64` call (an `ExactCallKey`
  constructor in `kernel_term/written_word/exact_call.rs`). The caller is
  `float_to_integer_conversion_value` in `eval/expression`.
- `machine_word_root` (`execution_value.rs`) is a total match on word kind.
  `FloatArithmetic` there still uses `owned_written_machine_operand`
  (`TODO(M5-delete): X`; `machine()` treats it as unreachable at integer
  formats). Stored non-float `PureFunctionApplication` deliberately keeps its
  written-call root, because the equality graph interns old words and its
  facts apply to that root (regression:
  `storage_contract_tests::a_fact_about_a_written_word_call_applies_to_the_stored_call`).
  Revisit once the equality graph takes roots.
- `KernelTermImport::machine(format, &OldMachineTerm)` is total for corpus
  kinds. Its three unreachable arms (`FloatArithmetic` at an integer format,
  `IntegerAddress` narrower than 64 bits, unadmitted `MemoryLoad`) have zero
  census hits. `machine_arithmetic` is not total.

### Memory history, loads and canonicalization

Files: `memory_history.rs` (180), `memory_history/**` (66),
`eval/memory_loads.rs` and `eval/memory_loads/**` (about 224),
`assumptions/memory_reasoning.rs` (35), `reasoning/memory_resolution.rs`
(17), `primitives/memory_state.rs` (60), `primitives/resource_algebra.rs`
(16). `primitives/memory_equality_index/` is done.

1. **Delete the written canonicalization** (`canonical_term`,
   `canonicalize_atomic_loads`, `canonicalize_atomic_loads_deep`). The root
   equivalents are `canonicalize_root_at_stage(root, RootStage::{Structural,
   Selection, Fused}, canonical_stage_read)` and its wrappers
   `structural_root`, `canonical_root`, `select_stored_integer_expression`
   (memory_history.rs ~5841) and `compatibility_root`. Where an `Old` arm
   sits beside a `Shared` arm, import once with
   `KernelTermImport::default().machine(format, &word)` and take the root
   path. Production callers (`git grep -n -E "canonical_term\(|canonicalize_atomic_loads(_deep)?\(" -- src`):
   - `memory_history.rs` 30, `eval/memory_loads.rs` 10,
     `assumptions/memory_reasoning.rs` 1;
   - `equality_rewrite/shared.rs` 7, `proposition_reasoning.rs` 6,
     `condition_reasoning/overflow_intervals.rs` 6, `assumptions.rs` 5
     (~929, ~975/978, ~1223 `equality_graph_term_key`, ~12169),
     `checked_scalar_facts.rs` 4, `checked_order_bounds.rs` 2,
     `condition_reasoning/bounds.rs` 2, `search/proposition_search.rs` 2,
     `term_rewrite/common_boolean.rs` 2, `signed_arithmetic/atom_keys.rs` 2,
     `api/contract_certification.rs` 2 (~3151, byte count),
     `surface/proof/proof_object/step_application.rs` 2;
   - one each in `substitution.rs`, `signed_arithmetic.rs`,
     `fact_reasoning/computation.rs`, `equality_rewrite.rs`,
     `kernel_term/addresses.rs`, `functions.rs`, `equality_graph.rs`,
     `condition_reasoning/order_paths.rs`, `condition_reasoning/memory_conditions.rs`
     (~372), and `decision.rs` `wide_loads_have_same_canonical_value`.
   Then delete the functions and the tests that only pin them
   (memory_history.rs tests at ~8667, ~9637, ~11114, ~11135 are marked).
2. Remaining `memory_history.rs` production code: `transport_framed_atomic_bitvector`
   and `normalize_exact_memory_loads_in_bitvector` (blocked on step 6 and the
   `map_leaf` callers); `collect_bitvector_read_points` (blocked on root
   nodes for float and generic written-cast payloads; see the "X root node
   for …" TODOs around lines 665–761, 1116, 1381, 1496, 5974); evidence APIs
   such as `atomic_memory_load_equality_evidence` (~4068) and
   `uint64_values_known_equal`.
3. `eval/memory_loads.rs`: `canonicalized_offset_index_term` and
   `written_offset_index` (callers in `eval/operators.rs`, `spec.rs` ~5921 and
   `canonical_scaled_offset` ~6090, `surface/lowering/contract_environment.rs`,
   `kernel_term/reads.rs`); `canonical_form_of_load`; `select_scalar_reads`.
4. `memory_state.rs`, `memory_reasoning.rs`, `resource_algebra.rs`: not
   started. `AlgebraicValue::Program` in resource arguments stores an old
   `ProgramValue` (`functions.rs`, about 3,100 references at last count) and
   needs a representation migration through resource
   algebra/matching/framing/display.

### Evaluation, specs, pointers and ranges

- `exact_pointer_offset_i64_with_guards` (`eval/operators.rs`): callers use
  `.structural_value()`, an `OldMachineTerm`. Produce a root directly.
  Unblocked now that #6967 is in.
- `object_pointer_address` must produce an access-class-annotated root
  (built at construction, fact-stable). Waiting test:
  `annotated_alignment_premise_tests::alignment_certificates_cite_the_exact_annotated_premise`
  (`condition_reasoning/order_paths.rs` ~3700).
- `MemoryRange` constructors (`new`, `new_with_element_width`, `new_wide`,
  `from_pointer_value`, `from_pointer_value_wide`) take views through
  `range_bound(format, view)` (`eval/primitives/contracts.rs`). About 617
  callers are wrapped `Old(&x)`. Convert production callers first, then
  delete `range_bound`'s Old arm. The same applies to `SubobjectBounds::new(_, Old(..))`.
- `with_element_count` / `with_replaced_element_count` already take a view
  and split only in `MachineComponent::element_count`. Delete the Old arms
  once callers pass `Shared` (grep `with_element_count(Old(`).
- `checked_narrowing_identity_readings` can now use the view form of
  `IntegerTerm::from_machine`.
- `AllocationSize::bytes`, `MemoryBlock::size` and about 20 `block_size`
  callers: branch `claude/omt-b-blocksize` has root forms for these and the
  derivation `bytes` fields. It is unfinished and may not compile.

### Condition reasoning

Counts after #6966: `decision.rs` 66 (about 12 production), `memory_conditions.rs`
12, `narrowed_casts.rs` 6, `order_paths.rs` 5.

1. **Narrowed casts.** `narrowed_cast_written_carrier(&OldMachineTerm, source)`
   (`narrowed_casts.rs` ~196, re-exported at `condition_reasoning.rs:11` and
   `assumptions.rs:166`) and `PureFactContext::narrowed_cast_carrier` (~218)
   are the old forms. The root rules exist: `narrowed_cast_identity(view, ..)`
   (~46) and `assumptions.rs` ~9249 `decided_narrowed_cast_carrier(view) -> Option<KernelTerm>`.
   Convert:
   - `decision.rs` ~2596 in `simplify_bitvector_under_assumptions` (the
     native simplifier, ~2553–2665): use `decided_narrowed_cast_carrier`;
     convert the result only where the surrounding native code still needs a
     word, with a TODO.
   - `term_rewrite.rs` `widened_narrowed_cast_carrier` (~4470) and
     `narrowed_cast_carrier` (~4506, calls `narrowed_cast_written_carrier` at
     ~4518; called from ~10541): build the carrier as a root.
   - The test caller in `scaling_tests/.../narrowed_casts/tests.rs:40`.
   Then delete the old functions and re-exports.
2. **`order_paths.rs`.** The annotated alignment test above, and the import
   at line 4. `scaled_int32_offset(view)` keeps `AddressOffset::scale_int32`
   for written words (`TODO(M5-delete): X`).
3. **`memory_conditions.rs`.** `ResolvedMemoryLoad::Native` remains for
   non-integer cell values (e.g. `ProgramValue::Bool(value) => value.old_form()`
   ~345). `into_compatibility_word` feeds load normalization in
   `memory_history.rs` ~8604. `memory_loads_proven_equal(&Old, &Old)` (~235)
   wraps `memory_load_operands_proven_equal`; convert its callers
   (`memory_resolution.rs` tests ~3758/3774, `memory_conditions.rs` test ~655,
   `scaling_tests/kernel/eval/memory_loads/tests.rs` 259/282), then delete it.
4. **`decision.rs`.** The native simplifier (item 1); the fold arm at
   ~2832/2835; float bit equality at ~988 (no float view yet); test helpers.
5. `selected_conditions.rs` `memory_condition_match_tests::compound_memory_condition_candidates_preserve_states`
   kind 2 (~490–500) can now move to roots. Build each offset as producers
   do: `<AddressOffset as OffsetTree>::int32_scaled(eval::canonicalized_offset_index(MachineOperandView::Shared(&root)).unwrap(), 4)`.
   `test_terms::scale_int32_root` and `scaled_int32_root` wrap with
   `from_shared` and do not select reads; don't use them for this.

### Other production areas

These have no detailed notes beyond the counts in [Status](#status) and the
TODO markers in the files.

- `reasoning/substitution.rs` (277): `substitute_bitvector_variable` has
  external callers only on old and oracle paths. Delete the engine and its
  internal `stored_word` arms after the callers convert. One TODO for
  `load.into_word()`.
- `assumptions.rs` (243), `proposition_reasoning.rs` (142),
  `variable_collection.rs` (90; `RetainedIntegerScopeSummaries` ~5398),
  `functions/**` (102).
- `equality_graph/**` (158): fact lookups take views; `fold_arithmetic` is
  deleted.
- `api/**` (88) and `execution_value/**` (153). In
  `api/contract_certification/retained_syntax.rs`, the written-input unwraps
  at ~366–380 and ~531 (`TODO(M5-delete): X`) are an artifact of the
  `WrittenMachine` vs plain-root distinction and go with step 7. Branch
  `claude/omt-b-retained` turns retained-syntax float operands into roots
  (untested).
- `src/surface/**` (845, much of it tests).
  `smart_closures.rs` `to_integer`: branch `claude/u-to-integer-root`
  (`0b08aec6`) uses `machine()` plus `from_exact_root(..).expect(..)`, with
  an explicit reinterpreting conversion when an observation has the other
  32-bit signedness (an `int32` observation of a `(uint32)` cast, or a
  `uint32` observation of an `int32` read). Fast-gate tests pass 468/468;
  the full build was not checked.

### Tests

Test-file conversion was paused, not finished. Under the
[rules](#rules), convert tests when a production change breaks them, and
convert the rest before the final deletion. Pushed work:

| Branch | Content | State |
|---|---|---|
| `claude/omt-scaling-batch8` (`13e522da`) | scaling `kernel_term.rs` 31→19, `kernel/tests/memory_reasoning_tests.rs` 34→27, scaling `proof_object/tests` 69→62 | rebased head not rechecked |
| `claude/omt-t-scaling-roots-2-wip` | scaling `exact_word_address_tests` 32→0, `machine_integer/tests` 28→11, `spec/arithmetic_domains` 26→0 | compiles; tests not run; bounds not reviewed |
| `claude/omt-scaling-batch-10-wip` (`f8b9988c`) | scaling `equality_rewrite/tests` 67→3, `proof/object/tests` 56→10, `memory_equality_index/tests` 38→3, `arithmetic_special/normalization` 36→4 | one compile error (an Old-vs-root `assert_eq!`) |
| `claude/omt-equality-object-wip` (`0788b0ca`) | earlier equality/object scaling WIP | superseded by batch 10 |
| `claude/omt-t-scaling-handoff-wip`, `claude/omt-w2-scaling-handoff-wip` | old lane-wide draft | does not compile; reference only |

Known test fixes:

- `term_rewrite/shared_source_tests.rs` `rewritten_opaque_observations_match_fresh_lowering_without_exports`
  builds its expected value with `from_shared`. Use
  `SharedMachineIntegerTerm::observe_shared(UInt64, sum(replacement))`:
  `TermRewrite::integer()` matches fresh lowering, so this is a test bug,
  not a verifier bug.
- `kernel/tests/memory_reasoning_tests.rs` `composition_store_separation…`
  costs [242, 241, 241] on roots against [241, 241, 241] old-form; the extra
  unit is not yet explained. `load_equality_resolves…` waits on step 4's
  `from_exact_root` read admission.
- The nightly-gated scaling test
  `cursor_execution_load_binding_work_is_deterministic_and_output_sized`
  fails at size 32 (4,133 > 3,077) on master, independent of this migration.

## Identity rules

- A `MemoryLoad` producer keys on its declaration (`block_payload`, the
  declaration `Arc`), so each producer raises with its own spelling.
  Equality between two spellings of one value belongs at the observation
  identity: `SharedMachineIntegerTerm::observe_shared` or
  `observe_call_root` (`ExactShared { producer, identity }`). Don't compare
  producer roots or `from_shared` results to test value equality.
- A retyped observation (`with_machine_observation_type`, e.g. the Int32
  view of a UInt32 cast) is a distinct root from its producer. Decide per
  test which identity is meant before changing code.
- Root ids depend on interning order. Compare roots, never fresh ids.
- Offset indices go through `eval::canonicalized_offset_index`, which always
  runs selection (#6959), so a registered load variable is renamed to its
  read. `KernelTermImport::machine_arithmetic` does the same via
  `scalar_read`; root paths reproduce it with `RootPlan::Rename` at the
  Selection stage.
- After the migration, a root's type plus explicit `MachineCast`,
  `IntegerToMachine` and `BoolCast` nodes carry width. The
  `WrittenMachine`-vs-plain-root distinction at width boundaries goes away.
- `wrap_root` (#6964) must admit every root the old export →
  `from_written_word`/`from_exact_word` round trip admitted, or execution
  panics "unsupported written machine output" (`execution_value.rs` ~640).
  The hard case was an Int32-typed `MachineCast { source: Int32, destination: UInt32 }`
  (mdtest `a_bounded_wrapped_difference_does_not_define_the_signed_one`).
  Don't call `machine_read_leaf()` to select a read; it caches a leaf on the
  shared root, and tests assert `!root.has_cached_machine_leaf()`.

## Hazards

- **Two spellings of one conversion.** `KernelTerm::machine_cast_folded`
  reads a 32-bit operand of a 32→64 extension at Int32. The checking and
  import constructors (`checking_legacy_machine_conversion`,
  `SharedMachineIntegerTerm::index`) read it at the cast's source type. A
  value built both ways has two identities. #6967 fixed the one site that
  caused a false acceptance by building the wide pointer index with
  `checking_legacy_machine_conversion(UInt32, UInt64)`. The general hazard
  remains: unify the spellings, or make one constructor canonical.
- **Exact-address effective types.** `HeapEffectiveTypes::class_at` keys on
  the exact `Address`, so any spelling split between a store and a read of
  one address loses the recorded type. Treat a new identity split near
  memory addresses as a possible soundness bug and test with the #6967
  regression.
- **Old constructors normalize.** `OldMachineTerm::add` folds, and
  `address_offset_equal` over written words identifies named loads with raw
  reads. A test that was trivially equal on written words can fail on roots
  without a regression; check before changing the verifier.
- A test helper that is cheap on written words can hide scaling costs. Keep
  measuring with the deterministic work units.

## Validation for closure

1. Delete `OldMachineTerm`, legacy operand alternatives, old-tree caches,
   and compatibility constructors and exporters. The supported targets
   compile without the old enum, and the branch gate passes.
2. A machine word passed to a pure function has two argument forms,
   `PureFunctionArgument::Value` and `PureFunctionArgument::SharedMachine`.
   Once `SharedMachineIntegerTerm` carries exact producer payloads (selected
   read spellings, call producers, 64-bit producer keys), build only
   `SharedMachine` for machine words and delete
   `ArgumentKey::shared_machine` and the hand-written `PureFunctionArgument`
   comparisons.
3. On one merged deletion SHA, run the integration gate, deterministic
   scaling tests (`cargo nextest run --lib -E 'test(/scaling_tests/)'`),
   the regular-corpus fact-stability audit, the raise/lower census, and
   checked expansion and replay. Use the commands and baseline from the
   [deletion probe](https://github.com/clicklang/click/pull/5719).
4. Require zero fact-stability differences. Check exact round trips,
   successful and refused proofs, binder scope, historical read identity,
   and branch isolation. Measure related DAG growth and unrelated context
   growth in deterministic work units. Resolve representation, round-trip,
   rule-parity and scaling regressions before removing this item.
   [Raise/lower principle](../docs/internals/raise-lower-principle.md)
