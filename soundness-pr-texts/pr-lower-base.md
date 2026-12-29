# Keep a range at its lower base when a call gives a cell back

A call on `a + 1` takes a cell out of `a[1..5]`. When the call returned, Click wrote the rejoined range as `(a + 1)[0..4]`. Those are the same bytes, but a read through an equal pointer was then refused:

```c
/* requires d == a; owns a[1..5]; */
touch(a + 1);      /* owns cell[0..1]; */
return d[2];       /* missing resource fact `views d[2]` */
```

Nothing false was accepted. The refusal is older than #8140.

## Change

When both pieces can be written over either of two bases, the join is made over the lower one, unless the range would then start below it. So `a[1..5]` comes back as `a[1..5]`.

Design check
- Part: resource context (fast).
- Why this part: the join already happens here after every call that borrows memory, with no proof text.
- Fast: it reads only the two pieces being joined, and compares the constant starts of at most two candidate ranges. It looks nothing up and scans nothing, so there is no new scaling test.
- Fact-stable: no lowering changes.
- Failure: the existing "missing resource fact" message.

## Effect

Compared with master f77ae569a6:

- 7,000 random programs: none of the 4,030 false ones is accepted. 19 more correct ones verify and 2 are newly refused.
- 10,187 proof files in the repository: only the new `pass` test changes.

The two losses have `d == a + 1`, hold a range starting at `a[1]`, and in one of them the body is `touch(a + 1); one(d + 3);`, where `one` owns the cell. Master already refuses `one(d + 3);` without the call before it. That call used to rewrite `a[1..5]` as `(a + 1)[0..4]`, which happened to match `d`. Writing the contract as `consumes (a + 1)[0..4]` makes it verify, and the same change works for the other; the C does not change.

## Tests

Two new mdtests: the range is read through the equal pointer after a call on its first cell, on a middle cell, and through the equal name; and the cell below the range is still refused through that name.

Checks run: `scripts/check.sh` passes (11,383 tests, then the 5 gate suites), except the Rust Charon suite, which was skipped. It took 10m34s on a loaded machine. Clippy and formatting pass. The fact-stability audit has 0 failing of 1,021,209. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
