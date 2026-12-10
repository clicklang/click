# O-group inventory: affine/order reasoning that still reads or builds OldMachineTerm

Measured on master 537f2b7ca5 (2026-12-10).

- `o-group-old-uses.txt`: production (non-`cfg(test)`) lines in the O files that name
  `OldMachineTerm`, `old_form`, `MachineOperandView::Old`, `written_predicate_operand`,
  `written_comparison_operands`, `legacy_word` or `native_call`, grouped by enclosing function.
- `o-group-attribution.tsv`: omt-census conversions attributed to the nearest O-file frame.
  Local uncommitted probe: every 16th outermost conversion captured a backtrace (release,
  line tables) and was credited to the first frame in an O file; counts are x16 estimates.
  The probe run counted 1,269,164 conversions (unprobed master: about 1.46M); backtrace cost
  shifts some deadline-bounded fixtures, so treat the numbers as proportions.
  About 91k (7%) of conversions have an O frame on the stack.

O files: signed_arithmetic.rs, fact_reasoning.rs, proposition_reasoning.rs (order_endpoint_key),
difference_graph.rs, difference_graph/operand_views.rs, condition_reasoning/order_paths.rs,
retained_order_bounds.rs, contradiction_endpoints.rs, observation_comparisons.rs, checked_scalar_facts.rs.

## M4 blocker: `canonical_term` alias in `ScalarOperandKey::canonical` (Shared arm)

Measured on master ab2e5c8927 over 6719 mdtests: 4,440 Shared roots (all `MachineBinary`) fall back to
`ScalarOperandKey::for_format(ty, Old(&canonical_term(&root.written_operator())))`
(checked_scalar_facts.rs, `canonical`); gate: 1,903. `canonicalize_retained_order_arithmetic`'s read
callback refused none of them; `canonicalize_retained_tree` (memory_history.rs, stored-arithmetic mode)
refused all of them, on one of:
- (a) a subterm that is not MachineBinary/MachineUnary, plain word, or a held read (cast, If, call, ...);
- (b) a read that is unregistered, has no read version id, or no written integer format.
The code calls this by design ("A mixed tree uses the compatibility walk"). `canonical_term` is
read-over-write load canonicalization plus scalar-read selection, not affine normalization, so a typed
affine form cannot replace it byte-identically. Removing it = mixed-tree retained read canonicalization.
The (a)/(b) split probe is parked (coordinator, 2026-12-10).

## Twin-in by retype path and width (master ab2e5c8927, 6719 mdtests)

`twin-in-width-split.txt`. Unlike the earlier census (`twin-origin.txt`, 55,103 hits), this run also marks
the generic shallow retype (`KernelTerm::intern(Program(format), node.clone())` in
`with_machine_observation_type`), which the earlier census did not count. TWINKEY-IN total 738,707:
- generic, same bit width: 467,907; generic, width-changing: 223,113
- plain-word 32-bit (cached): 25,009; If/Match arms, same width: 22,360; width-changing: 35
- plain_word32_evidence: 283
Same-width total 515,559 (69.8%), width-changing 223,148 (30.2%).

## Width-changing retypes (observation only; not investigated)

`with_machine_observation_type` is not width-preserving: 146,170 width-changing calls on the corpus.
Top shapes (term type -> format, node kind): Int32->UInt64 Variable 79k, Int32->Int64 Variable 23k,
Int64->Int32 MachineBinary 21k, Int64/UInt64->Int32 literal/load/cast/If several k each; also
UInt8<->Int32, UInt32->Int64. Top callers: kernel_term/machine.rs:36 `from_written_machine_leaf`
(~101k), equality_graph.rs:211 `MachineAtom::from_numeric_operand` (28.9k), integer.rs:1632,
machine.rs:1313, equality_rewrite/shared.rs:977, folds.rs:232, fact_keys/fold_keys.rs:286/287.
The probe compared the root's term type with the target format, not a binary node's operator format,
so "Int64->Int32 MachineBinary" may be a 32-bit operator whose term was typed Int64 being read back at
its own format, or a genuine narrowing. Whether consumers read a width change as truncation or
extension (`shared_value_reading`, `value_reading`) is unverified.

## A2 (long-term, not started): format-carrying operand view

B1 ships as A1: the observation key is (format, same-width erased root); the observation keeps its source
root and builds the same-width retype lazily, once per observation, only when `operand_view()` is read.
The full producer-side fix (b) is A2: `MachineOperandView::Shared` carries the observation format (or a
`Reading { format, root }` variant), and every signedness/width read on a shared view goes through it.
Scale at master b38b828a3c: MachineOperandView in ~247 kernel files, ~195 `Shared(..)` match arms,
~1,600 `.operand_view()` calls. Route: (1) typed format accessor on the view, every consumer migrated,
behaviour-neutral (root.ty()); (2) the source flips to the observation format. Crosses lanes (Y's
condition-side files, X's comparison.rs); the coordinator schedules it.
