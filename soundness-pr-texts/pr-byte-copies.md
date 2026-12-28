# Follow byte copies back to a new block's pointer

`uintptr_t b; memcpy(&b, &n, sizeof(b));` leaves in `b` the integer of the pointer `n`. Click lost track of that at the call. So it accepted comparing `b` with the integer of a pointer that may have been kept from a freed block, which it refuses for `(uintptr_t)n`.

This gives a wrong result. Master e4eaa9afcd proves that one such function returns 2; GCC 13 at `-O2` returns 1 once the allocating function is inlined. There a loop leaves the new block in a pointer, `memcpy` copies that pointer into an integer, and the function stores through the pointer after comparing. This change refuses it. (Clang 18 at `-O2` also returned 1 for a similar function that calls `malloc` directly; that version was not run through Click.)

What is refused now, when the other side is not known to be live or null:
- An integer read after `memcpy` or `memmove` copied it from a new block's pointer, or from an integer made from one. That covers copies of copies, copies through a byte buffer or a record, and copies made before an unrelated `if`.
- A pointer read after such an integer was copied into it.

How it works:
- The memory step of a call records what its contract says it copied: destination, source and byte count (`CopiedBytes`, `src/kernel/primitives.rs:7869`; `copied_bytes`, `src/kernel/functions.rs:3627`). This comes from the contract, not from the function's name.
- The existing search for what an integer read may give follows the copy to its source instead of stopping at the call (`recent_values_possibly_read`, `src/kernel/eval/memory_loads.rs:5941`; `values_reaching`, `src/kernel/primitives/memory_state.rs:693`). It also passes calls shown not to write the cell, and looks into both arms of an `if`. It still looks at 16 steps in all.
- A loaded pointer is checked against the integers its cell may hold (`integers_possibly_read_as`, `src/kernel/eval/operators.rs:7739`).

Correct program newly refused: 1 of 2,000 random ones with byte copies. It copies `n` into an integer with `memcpy`, sets a pointer to `n` in one arm of an `if`, and compares the two afterwards. Click already refuses the same comparison with `(uintptr_t)n`. Any one of these fixes it:
1. Compare inside the arm that assigns the pointer.
2. Assign an integer in the arm instead of a pointer, as `a = (uintptr_t)n`.

Review found one more: `n` copied into an integer that is then overwritten by two copies of 4 bytes each. Overwriting it in one copy is accepted.

Known gaps, listed in `undefined-behavior.md`:
- An integer that one arm of an `if` overwrites, compared after the `if`. Click gives it a fresh unknown value there. All 128 wrong random programs that are still accepted have this form. It does not need `memcpy`: `if (k) { b = (uintptr_t)n; }` does it too.
- Bytes copied one part at a time by the program, or by a called function, unless its contract states the copy the way `memcpy`'s does.
- An integer's bytes copied into a pointer in an arm of an `if`, compared after the `if`.
- A pointer converted back from the integer by a called function.
- A copy more than 16 steps back.

Design check
- Part: symbolic execution (fast)
- Why this part: the check decides whether a comparison is defined, on every step that compares
- Fast: the search is keyed by the read's cell and point and takes at most 16 steps; a copy's source is one lookup, or one range query that takes at most 16 cells. Test: `values_a_copied_integer_may_have_are_looked_for_in_bounded_work` (2, 32, 128 copies; 2, 32, 128 source cells)
- Slow: nothing
- Fact-stable: facts only show that a call or store missed the cell; they allow or refuse the comparison and do not choose its term
- Failure: the existing refusals, unchanged

Measured against #8171, before the latest merges with master:
- 9,884 mdtests, examples and design files: only this change's own tests changed verdict.
- 2,000 random programs with byte copies: 472 wrong ones were accepted before and 128 are now; 1 of 655 accepted correct ones is newly refused.
- 3,000 random programs with loops, joins and calls: no verdict changed.

Tests: `scripts/check.sh` (11,344 tests), Clippy and formatting. `click audit fact-stability`: 0 failing of 1,013,903 checks. The nightly suite, including the `charon_` tests, was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
