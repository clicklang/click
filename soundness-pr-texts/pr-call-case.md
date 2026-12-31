# Judge a returned pointer's byte step in the range of its one stated place

#8315 made Click refuse a correct shape that it accepted before: after `int *b = id(a + n);`, where the contract says the call returns its argument, a step back from `b` by part of an element.

The facts equate `b` with the one place `a + n`. Click looked for a held range starting at `a + n`, and there is none: the range `a[0..n]` starts at `a`. It now looks there too.

This only affects correct programs that were refused. The limit is removed from `docs/concepts/memory-model.md`.

```text
Design check
- Part: checking of C pointer steps (fast)
- Why this part: every executed byte step is judged there, by the held range it stays in
- Fast: one more keyed lookup. When the facts equate the pointer with exactly one other pointer, the range is read from the base index at that pointer (as before) and then at its object's start (new). No loop over ranges, facts or candidates. Scaling test `a_byte_pointers_step_does_not_ask_unrelated_ranges` has a new case for a returned pointer: work 6,236, 6,324 and 6,753 beside 4, 16 and 64 unrelated ranges
- Slow: not touched
- Fact-stable: the lookup only decides whether the step is inside a held range; no term changes
- Failure: a step nothing bounds is refused as "pointer arithmetic left the pointed-to object"
```

**What stays refused.**

- a step out of the range, back past an element or forward past the end
- a pointer whose contract gives two places (`result == a or result == b`)
- a pointer that only compares equal as an address (`if (p == a + n)`): it may start another object
- a place that has changed since the call: `n` reassigned, or the array freed

**Tests.** Four new mdtests: the correct shape, the step past an element, two stated places, and the address comparison. `master` refuses all four; the last three stay refused.

**Checked.**

- On an earlier `master` with #8332's change: `scripts/check.sh` passes (11,704 unit tests, all mdtests); it ran past its ten-minute budget. Clippy and `rustfmt` pass on this head.
- Generated programs, compared with a build of #8332's change. 5,527 wrong ones: none accepted. 2,828 correct ones: 137 gained, none lost.
- Audits: fact-stability has 0 failing of 562,125. Raise-lower has 23 failing of 214,361, the same number as `master` with #8327.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.
- A second, separate set of 4,287 programs, compared with #8332's change: no wrong one is newly accepted, no correct one is lost, and 537 correct ones are gained.

**Not run.** The nightly suite.

**Known limit.** Steps by an `unsigned long` `n` in elements and then by `(long)n` in bytes still need a line. `docs/concepts/memory-model.md` names it.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
