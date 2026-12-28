# Stop loops and calls paying for the arrays and buffers beside them

```text
Design check
- Part: memory reasoning and the resource tracker (fast)
- Why this part: every call and loop asks, for each cell it could keep, whether a write misses it.
- Fast: owners are read from lists keyed by block, by block and base scalar, and by base root. Whether a scalar may be related to another address is one read of that scalar's fact bucket. Scaling tests: `a_call_or_loop_beside_unrelated_arrays_grows_linearly_with_them` (4, 8, 16, 32 arrays) and `a_call_at_a_symbolic_place_ignores_the_cells_of_a_viewed_buffer` (4 to 64 cells).
- Slow: not touched.
- Fact-stable: no lowering change. Facts only select which owners are asked and whether an order search is worth starting.
- Failure: messages are unchanged.
```

All pointer parameters share one block, so keeping one cell across a write asked every owner in the function, and when none answered, ran an order search. Both grew with unrelated arrays and buffers.

Owners are now listed by the scalar or root they are based at, and only those that could hold the write or the cell are asked. If a held fact may relate the cell's scalar to another address, the whole block is asked as before. The order search is skipped when no fact relates the pointer and the written range does not mention it, because then it can only miss. A guarded fact counts by its conclusion alone: Click applies `implies` only forward, never backwards from a false conclusion.

The first commit is about the work counter, which runs on every step. Its rarely used reporting code made it too large to inline in some builds, so an unrelated edit could add about 3% to every verification; the second commit did exactly that. The reporting is now in separate cold functions. Charges and messages are the same.

Work units, before → after:

| Beside | 2 | 8 | 32 | 128 |
|---|---|---|---|---|
| Call, other arrays | 2,027 → 1,957 | 6,017 → 4,537 | 42,857 → 17,737 | 524,297 → 116,617 |
| Loop, other arrays | 16,313 → 16,259 | 21,485 → 20,309 | 58,013 → 37,949 | 457,565 → 131,549 |
| Giving an array away | 8,749 → 8,694 | 26,887 → 25,932 | 120,319 → 104,964 | refused at the limit → 582,372 |

A call at a symbolic place beside viewed cells: 357,146 → 197,490 at 8 cells, 557,690 → 236,041 at 16, and refused at the limit → 313,166 at 32. A few cases cost slightly more: a call beside 128 buffers +5.6% (11,400 → 12,040), the others under 1%.

Instructions, optimized build, against master 4a685f8066:

| File | Counter commit | Arrays commit alone | Both |
|---|---|---|---|
| linked-list | -0.12% | +2.34% | -0.29% |
| ring-buffer | -0.15% | +2.37% | -0.27% |
| owned-vector | -0.13% | +2.87% | -0.20% |
| ordered-keys | -0.12% | +2.86% | +0.01% |
| binary-tree | -0.12% | +2.42% | -0.18% |
| concurrency-fork-join | -0.23% | +3.23% | -0.15% |
| refcount | -0.12% | +2.48% | -0.24% |
| jsonc-refcount | -0.13% | +2.41% | -0.31% |
| call beside 8 viewed cells | -0.28% | | -15.74% |
| call beside 16 viewed cells | -0.33% | | -26.50% |

Ordinary files cost the same as before; only functions with several arrays or viewed cells get faster.

Tests, before the latest merge with master: `scripts/check.sh` and Clippy pass. With and without the counter commit, four examples charge identical units in every profile row, and the tactic-limit and run-limit messages are byte-identical.
On the arrays change with the same diff, one master earlier (d6b56cd4eb): 9,412 mdtests, nightly included, and the examples gave no new failure against master. A separate attack with 1,010 generated programs gave the same verdict on every one: none of 684 correct programs lost, none of 68 false ones accepted. Nightly scaling tests failed only the three that master also failed.
Not run: the nightly tests on this exact head, and the C and Rust integrations.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
