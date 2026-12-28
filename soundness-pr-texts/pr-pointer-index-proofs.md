# Write out the int32 pointer index proofs' overflow steps

The gate test `standard_library_theorems_are_proved_by_their_own_entry_point_3` has come close to its 30-second limit, and passed it on one slower machine. The ten `*_pointer_add_int32_as_uint64` theorems added in #8113 are a large part of its time.

Each proof left `defined(i - 1 + 1)` to the search that closes an applied theorem's requirement. That search took about 262,000 of the proof's 360,000 units of work. The proofs now state the bound with theorems the library already has, and take `i == 0` from the order theorem instead of a search.

- Theorem statements, the time limit and the search are unchanged.
- Each proof is eight lines longer.
- `docs/reference/library/index.md` shows the same proofs, so it changes with them.

Measured on c390e1e729 on a 4-core machine, running the test alone, three runs each:

| | before | after |
|---|---|---|
| Work per proof (the `uint8` one) | 360,000 units | 94,000 units |
| The ten proofs together | 3.75 s | 1.41 s |
| The whole test | 8.8-9.2 s | 6.0-6.5 s |

The remaining time is spread over the test's other 133 theorems.

Testing: `scripts/check.sh` and Clippy with warnings denied passed on 4a685f8066, before the latest merge with master. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
