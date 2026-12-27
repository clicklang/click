# Compare scaling tests' large inputs with each other, not with the smallest

Six nightly scaling tests fail after #8046 and #8076. In three, the smallest input got cheaper, and the limit was computed from it. The other three look up memory they never registered. This changes only the tests. **It changes checked-in limits.**

"Old" below is e3e13af0e9, the day before; "new" is this commit, on a master that includes #8100, #8101 and #8104.

**1. `overlapping_memory_view_clustering_handles_chains_and_equal_starts`**
- Old limit: each increase in work is at most 2x the previous increase, plus 128.
- New limit: each doubling of the input costs at most 2x the work, plus 256.

| Work at each doubling | Old | New |
|---|---|---|
| Chains | 2869, 5752, 11560, 23129 | 2089, 3888, 7836, 15685 |
| Equal starts | 1871, 3789, 7710, 15474 | 1494, 3032, 6197, 12449 |

Every size does less work than before. The chains failed because the first increase shrank to 1799 and the second is 3948, over the 3726 allowed. The test still adds quadratic work to its own numbers and checks that the limit rejects it.

**2. `narrow_` and `native_ownership_query_scales_with_selected_pieces`**
- Old limit: 256 pieces cost at most 96x the work of 4 pieces plus 256, and 192x the map visits plus 1024.
- New limit: 256 pieces cost at most 5x the work of 64 pieces, and 6x the map visits. At 64 pieces, work is capped at 8,000 and map visits at 120,000.

| Work / map visits | 4 pieces, old | 4, new | 64, old | 64, new | 256, old | 256, new |
|---|---|---|---|---|---|---|
| Narrow, first query | 266 / 1663 | 259 / 1627 | 3887 / 51804 | 4000 / 53421 | 15683 / 277935 | 16180 / 287222 |
| Narrow, repeated | 265 / 1663 | 234 / 1150 | 3886 / 44212 | 3855 / 45330 | 15682 / 230858 | 15651 / 241013 |
| Native, first query | 241 / 1790 | 234 / 1752 | 3671 / 58548 | 3784 / 60135 | 14630 / 299501 | 15127 / 308928 |
| Native, repeated | 238 / 1770 | 207 / 1253 | 3668 / 48607 | 3637 / 49831 | 14627 / 249313 | 14596 / 259376 |

**The largest inputs did get 3–4% dearer:** map visits rose 3.1–4.4%, and the first query's work rose 3.2–3.4%. This accepts that increase. It isn't what broke the tests: the new 256-piece numbers would pass the old limit computed from the old 4-piece numbers. They fail because repeated queries on 4 pieces now make about 30% fewer map visits.

From 64 to 256 pieces, work grows about 4x and map visits 5.1–5.4x. Quadratic growth would be 16x, so it still fails. The caps are about twice today's cost, so a uniform slowdown fails only once it reaches about 2x.

**3. Three memory index tests, no limit changed**
- `checked_attachment_is_flat_beside_unrelated_equality_history`
- `first_memory_occurrence_on_a_sibling_uses_closed_equality_state`
- `captured_interior_pointer_reads_keep_owned_bounds_and_opaque_base_identity`

Since #8076, looking memory up no longer registers it, so these tests now register their inputs first.

Tested: the six tests above, plus `checked_transition_projection_ignores_unrelated_caller_frame` and `composite_parameter_footprints_scale_with_parts_not_the_frame_or_alias_classes`, run by name with the nightly profile; all 8 pass. The full gate and the rest of the nightly suite were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
