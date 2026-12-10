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
