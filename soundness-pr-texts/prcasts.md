`click expand` could print a pointer cast that Click then refused to read back, so the expanded proof failed. There were two causes.

**A cast of a pointer read at another program point.** When the address being cast reads memory at an earlier point, the cast was written directly on that expression and did not read back as the same term. The printed proof now names the address first, `let saved_pointer: void* = …;`, and casts the name. This fixes 26 sites in `examples/rbtree/rbtree-augmented/rbtree_size_propagate.click` and 8 in `mdtests/a_struct_copy_in_a_loop_keeps_its_source.md`.

**A byte view of a pointer passed to a call.** A call's requirement is printed from the contract's own clause with the C arguments substituted. For `memcpy(&p, …)` that gave `(&p as (uint8 *))`, which Click refuses when it is written out. It now prints `((&p as (void *)) as (uint8 *))`, the accepted form. Arguments that already read back are printed as before. This fixes two sites in `mdtests/memcpy_record_pointer_parameter.md`, which began failing after #7833. The `memcpy` contract is unchanged.

Only printing changes: no kernel rule, contract or accepted program is affected.

**Tests**
- `a_pointer_cast_of_a_mixed_point_operand_round_trips` covers the first cause.
- `a_non_null_requirement_on_a_pointer_to_a_pointer_expands_and_replays` covers the second for the address of a parameter, the address of a local and a `struct node **`, each with a variable byte count. It also replays an `&h->n` argument with a literal count.

**Checks**
- `scripts/check.sh` passes. Clippy reports only a warning already on master.
- The full expansion audit has no site failures and 6 claim failures, all already on master.
- 578 of 581 nightly `surface_synthesis` and `expansion_tests` tests pass. The other 3 also fail on the base commit: `element_address_disequality_variants_expand_and_replay`, `loop_initialization_duplicate_clauses_keep_distinct_bodies` and `pure_apply_obligations_expand_to_explicit_have_and_bare_application`.
- The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
