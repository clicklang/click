# Migrate off `OldMachineTerm`

Soundness: soundness-adjacent. No false acceptance is known on master. The
migration has produced one: a heap `long` read through a `long long *` at a
computed `uint32` index verified. It was fixed in #6967; the regression is
`mdtests/a_heap_long_written_at_a_computed_index_read_through_a_long_long_pointer_is_refused.md`.
The cause was two root spellings of one `uint32 → uint64` conversion, so a
store and a read of one address had different identities, and
`HeapEffectiveTypes::class_at` keys on the exact `Address`. A new identity
split can therefore cause a false acceptance (see [Hazards](#hazards)).

`SurfaceTerm` represents source expressions. `KernelTerm` is the typed,
immutable, interned expression DAG used by evaluation, storage, checking,
rewriting, and raising. `OldConditionTerm` is gone. `OldMachineTerm`, the
owned tree of "written words" for machine integers, plus its compatibility
paths, is the remaining migration. This item is the complete handoff for it,
written when the multi-agent effort paused on 2026-12-13 (master
`3a8b47f934`).

## Status

Metric: `git grep -c OldMachineTerm <revision> -- src`, summed.

| Date | References | Files |
|---|---|---|
| Start of deletion-driven phase (2026-12-13 02:26 UTC) | 16,855 | — |
| 2026-12-13 16:26 UTC (`3a8b47f934`) | 8,722 | 478 |
| 2026-12-14 after #7030 (`20dbe1d5f6`) | 8,442 | 460 |

Other counters on `3a8b47f934`: 313 `TODO(M5-delete)` markers;
`collect_bitvector_carriers` 36 references; `TermRewrite::bits` at
`src/kernel/proof/term_rewrite.rs:10262`.

On `20dbe1d5f6`, there are 307 `TODO(M5-delete)` lines and 27
`collect_bitvector_carriers` lines. The latter are all in
`src/kernel/proof/term_rewrite.rs`, alongside `TermRewrite::bits`.

References by area on `3a8b47f934`:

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
collector. Steps 2–4 prepare predicate and operator producers for deletion.
Float conditionals and pointer counts can move independently once their
read and address identities are settled. All must converge before step 7.

### Step 1: shared IntegerToMachine operands (done)

#6978 allows an Integer conversion to retain its root across an opaque
observation boundary. Keep the boundary metadata for numeric observation,
definedness and rewriting. The typed predicate probe now passes
`MDTEST_FILTER=compare_integer_conversions_of_a_read`.

### Step 2: remove exports from predicate readers and operator import

#6978 reuses typed leaves when importing exact machine fields. Numeric
imports still need to resolve registered load names. #6979 keeps the
source format when widening a 32-bit index and removes redundant work
from compound guards and observation comparisons.

Predicate width checks walk retained operators. Comparison keys keep
Integer conversions and matches intact and select reads in arithmetic
roots. Wide orders use retained operands in the difference graph and
contradiction index. Keep the zero-export tests and scaling bounds,
including the variable collection bound for selected native reads.

### Step 3: switch `machine_predicate_operand` to `machine()`

The predicate builder now imports written inputs in exact field mode,
including both 128-bit match carriers. Export a cast with its stored
spelling and both formats. Reconstructing it from the spelling alone
can change its source. Check entry reads by their program point, address,
kind and observation identity (see [identity](#identity-rules)).

#6982 switched the main producer. The signed Int32 builder now uses
the same exact input path after folding literal pairs. A probe at that
site found identical roots for all 3,130 observed operands. The separate
written arithmetic walk and its wide-equality cache update are gone.
Numeric imports resolve load names independently of predicate construction.
Keep raw load descriptors for two written operands and preserve selected
reads when a shared operand is present.

### Step 4: remaining producer sites

Use `KernelTermImport::machine` or a direct typed root, never a
`written_machine_operand` fallback:

#6984 deleted the comparison arithmetic walk. `word32_compare_views`
and owned machine match bodies now use the exact importer. Retained words
admit owned read roots without populating a machine leaf. For 64-bit reads,
`from_read` enforces registration and point eligibility. Keep
`owned_read_roots_keep_their_selected_load_at_each_integer_width` and
`resource_read_collection_scales_with_selected_arguments`.

#6986 passes the selected `WrittenMachineRead` to cell creation. Keep registered
16-bit outputs, 128-bit canonical reads and narrow specification bounds on
their roots. The Surface printer must check for a recorded holding before
printing the source of a versioned word read in either representation.
Keep `a_recorded_cell_read_raises_by_the_keyword_named_local_that_held_it`.

Written unary and binary operators keep their selected operand roots.
Import visits casts and conditional arms directly, checking an opaque
Integer boundary only in arithmetic admission. A retained Click call
preserves the selected argument envelope. Exact replacement compares
the operator's typed children by source shape, including the common
call identity for boxed and shared arguments. Keep
`compound_exact_replacement_ignores_only_call_argument_carrier`,
`a_written_operator_keeps_the_selected_read_beside_its_declaration`,
`arithmetic_call_endpoint_keys_preserve_argument_identity_and_opaque_refusal`
and both mixed-call Surface raising tests.

Constants use their own format, including for narrow and wide readers.
Printing a retained literal must use its written spelling.

Remaining sites include:

- `machine::wrap_exact` is also exported as `wrap_exact_machine_value`
  (46 call sites on `f39f2de536`). Include those callers along with
  `KernelTerm::imported_scalar_as_native`
  and the direct test callers in machine.rs and boolean.rs. Then delete
  `wrap_exact`. A probe importing all words before `wrap_root` failed 14
  library tests. Preserve refusal of a UInt128 literal at UInt64, selected
  read spelling, deferred call arguments, float conversions and constant
  cell-store lookup costs. Migrate each producer with its own root.

### Step 5: float conditionals are typed roots

#6993 made floating `If` producers keep a typed guard and two typed arms.
The import and output walks use explicit stacks. Scope collection visits
both arms once per shared node. Constant evaluation follows just the
selected branch of a literal guard.

The exact and indexed read points were already distinct on `FloatRead`.
`KernelMemoryRead` keys a producer on `written_read_key()` and the address
declaration. The lost point in the draft came from interning equal
memories. A floating selection now retains its own storage payload with
the common logical key, including under negation and addition. Keep
`float_storage_keys_keep_the_selected_conditional_read` in both orders
and `float_selections_visit_shared_branches_once_and_evaluate_only_the_selected_path`.

#6996 moved floating rewrites to the `TermRewrite::float_root` worklist.
It rewrites the guard before scheduling the arms. Exact substitution
preserves both arms, including equal ones. Rewriting also retains mixed
call argument forms and reads at their selected point. Floating predicates
and numeric conversions use the rewritten root directly. Keep
`float_rewrite_visits_shared_conditional_arms_once`, the mixed call
scaling test and the conversion tests for signed zero and NaN.

Floating variables, raw literal carriers and selected argument producers
now stay on the typed walk. A bound variable is renamed before a free
substitution, and a replacement must match the use's sort and width.
Keep `typed_float_replacement_requires_a_matching_use` and
`rewritten_float_literals_keep_the_supplied_carrier_and_bits`.
The raw `ImportedScalar` case for unrecognized floating signatures
still calls `bits`. Preserve exact refusal of those inputs when removing it.

### Step 6: pointer element counts are roots

#6998 stores the count on a wide pointer as a `KernelTerm`. The address
and the count are separate children. `Pointer::element_count` borrows the
root, including for a pure application. Mapping, binder substitution,
canonicalization, framing and equality rewrite take that root directly.
An unsupported count rewrite must refuse the step. Keep the #6967
wide-offset spelling in the address walk.

The count's storage key defines ordering and hashing. Compare atomic
keys in place to keep unrelated subslice registry work constant. A
Surface name must additionally select the same written count and data,
including the selected application payload. Keep
`count_read_identity_keeps_the_selected_spelling_out_of_logical_keys`,
`framed_transport_carries_a_slice_application_count` and the subslice
scaling tests.

`Pointer::with_element_count` and `with_replaced_element_count` take
UInt64 roots. Resolving the data of a stored slice must keep a count
selected at a different address or state. Only a matching whole-slice
read selects both components together. Keep
`slice_comparison_keeps_the_selected_count_when_resolving_data`.

### Step 7: census, consumer-arm deletion, and the engine

Comparisons now expose their typed operands to the rewrite. An integer
observation or range endpoint supplies its producer root directly or
opens the exact stored input at its declared width. Preserve outer-scope
guard selection, the strict full-width bound on a small remainder,
and the cold-session work limits on growing composition prefixes.

#7015 moved carrier collection for typed operands, observations and
unsized calls to their selected producers. The two remaining entries to the
old collector reserve variables for the old rewrite and its match scopes.
#7017 moved call arguments to the same producers. #7025 preserved the
source width of nested casts. #7022 and #7030 converted pointer, fold,
graph and substitution fixtures to typed inputs.

`WrittenWordSlot::Binary` and `Count` are gone. Both now use `Produced`.
A count retains the selected slice even when its logical key is shared.
A binary retains the operator format and both exact children. Keep
`count_slots_keep_the_selected_slice_when_call_storage_keys_agree` and
`unsized_binary_slots_build_keys_without_reconstructing_other_words`.

1. Separate top-level inputs from nested slots in the census (`#[track_caller]` on the `KernelTerm::from_written_word_input`
   builders plus `crate::omt_census::wm_probe`). Census at the pause, by
   `WrittenWordSlot` kind (corpus / unit hits): Read 115,074 / 56,750;
   MixedCall 51,058 / 9,785; Compound 37,140 / 25,225; BoolCast 3,140 / 705;
   Address 3,002 / 5,005; Call 275 / 2,877; IntegerConversion 87 / 1,214;
   Leaf 0 / 373; Count 0 / 23; Binary 0 / 5; Produced, WordCall,
   FloatArithmetic 0 / 0.
2. Remove the remaining written consumer arms in `shared_comparison.rs`
   and `TermRewrite::float_root` as their inputs acquire typed producers.
   Check whole-call replacement before descending into unsized arguments.
   Preserve the selected point on a read and the declared types inside a
   numeric conversion.
3. The earlier top-level census misses nested arguments. A local trace
   of the unit tests exercised `Call`, `Leaf`, `Produced` and
   `FloatArithmetic` during argument collection. Migrate their nested
   builders and consumers before deleting those cases. A variable in an
   unsized argument cannot take the enclosing call's result width.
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
   the count as a separate root in `Pointer::map_addresses`.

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
- Symbolic float-to-integer casts now retain a `FloatConvert` at the
  requested destination. `RetainedWord64::from_operator_result` uses the
  exact C conversion call key. Keep both domain obligations and the
  carrier, read and nested conversion cases in
  `symbolic_float_casts_retain_the_source_and_both_domain_bounds`.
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

- **Widening indices.** A 32→64 extension reads its operand at the cast's
  source type. Keep folded construction, checking and import consistent.
  `widened_indices_preserve_the_stored_class_across_cast_producers` exercises
  both 64-bit destinations and distinguishes signed and unsigned inputs.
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
