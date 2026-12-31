# Bound a byte step by its exact place, not by an int32 sum

Click refused correct C, twice with an internal error instead of a reason ("could not raise the generated statement safety obligation"). No false statement could be proved.

- `int *b = a + n;` and then a step in bytes from `b`. Click asked that `n * 4` plus the step fits in an `int32`. C asks nothing of the kind, and #8315 already judges the exact byte position.
- `id(g + 1)` and then `b + (i - 1)` in bytes, in a block of known size. Click asked that `4 + (i - 1)` fits in an `int32`. Now the step itself is bounded by the bytes before and after the place: `-4 <= i - 1` and `i - 1 <= 4`. This applies only when there is one index from a known place. With two or more, Click bounds their sum as before, because two steps may cancel and only the sum shows it.

Both demands are gone. The bounds of the object are owed as before.

```text
Design check
- Part: checking of C pointer steps (fast)
- Why this part: every byte step is judged there; the change only removes two demands
- Fast: no new read, lookup or scan. The guard for an `int32` sum is skipped where the exact byte position is judged, and one byte index into a block of constant size uses the existing bounds of the index. The cost of a byte step stays covered by `a_byte_pointers_step_does_not_ask_unrelated_ranges`
- Slow: not touched
- Fact-stable: the demands are chosen from the program state and the pointer's domain, not from facts; no term changes
- Failure: a step nothing bounds is refused as "pointer arithmetic left the pointed-to object"
```

**Tests.** Five new mdtests:

- The two shapes above, and beside each a step out of the object, which is refused. `master` verifies neither correct one. It refuses both wrong ones, one of them with the internal error.
- Two steps that cancel, from a returned pointer into an array of constant size, in `int` and in bytes. `master` verifies it; an earlier version of this change did not.

**Checked.**

- On an earlier `master`: `scripts/check.sh` passes (11,703 unit tests, all mdtests); it ran past its ten-minute budget. Clippy passes on an earlier `master` too, and `rustfmt` on this head.
- Generated wrong programs: 5,527, none accepted. 3,588 of them try to reach a far position by wrapping a 32-bit sum.
- Generated correct programs: 2,820, compared with an earlier `master`. 53 are gained and none is lost.
- Audits: fact-stability has 0 failing of 594,401. Raise-lower has 22 failing of 215,464, none from this change.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.
- A second, separate set, compared with a recent `master`: all 3,493 wrong programs are refused, 111 more correct ones are accepted and none is lost.

**Not run.** The nightly suite.

**Known limits.** #8315 made Click refuse two correct shapes that it accepted before. Both still need a line; `docs/concepts/memory-model.md` now names them.

- After `int *b = id(a + n);`, where the call returns its argument, a step back by part of an element. State the position: `requires defined(((a + n) as (uint8*)) - 1);`. A repair follows in its own pull request.
- Steps by an `unsigned long` `n` in elements and then by `(long)n` in bytes. Add `have to_integer(n as int64) == to_integer(n);` and the bound over Integers, or drop the cast.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
