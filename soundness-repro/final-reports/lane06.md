# Lane 6 final report (19:14 UTC): pointers and addresses

Merged: #7607, 159 (#7627), 88 (#7646), 187 (#7665), 44 (#7685), 229 (#7703), 275 (#7748).
For the user: "reused addresses" (8, 34, 86, 166, 175), claude/soundness-06-reused-after-7702 1a635fa8, merged with d3245084, no PR
(large; it opens none without the user). 310 added lines under src, 127 of them tests.
- Two old tests must change: one correct program (a tree rotation with a callback) that Click refused until the proof stated an extra
  separation fact is now proved without it (`an_ownership_boundary_refusal_spells_a_goal_that_pastes_back.md`, and the nightly
  `symbolic_ownership_boundary_refusal_goal_pastes_back_as_a_have`). Two new mdtests cover the message.
- Costs: six kinds of true claim refused, four mdtests need one more contract line, the manual's rule on distinct objects changes.
- Library tests 8,609 of 8,609 on 067925c8; gate on the final head running. No nightly, cJSON or json-c.
Also 193 "refuse shared literals".
Suspicions, nothing false found: `loop_effect_segment_contains_range`, `candidate_memory_ranges_proven_separate`,
`for_pointer_direct`, `for_model_start_alias`, iterated.rs:739, `byte_resource`, `memory_ranges_structurally_disjoint`,
`covered_range`, `constant_range_span`, `pointer_read_addresses_equal`.
