# Require a loop pass to return every cell its head owns

```text
Design check
- Part: resource comparison at a loop's back edge, and matching checked evidence to a state (fast)
- Why this part: the comparison already runs there and accepted states that had lost a cell
- Fast: one indexed removal per open scope (states_are_compared_beside_their_open_members_without_a_scan, 16 to 1024 unrelated owners); one removal per owned range left at the loop head (unit_for_unit_equality_scales_with_the_ranges_held, 16 to 128 ranges, linear; about 130 work units per range in a full run, once per back edge, and only when the two states differ)
- Slow: none
- Fact-stable: lowering is not touched
- Failure: "loop state join changes resource ownership"
```

A loop pass could lose a cell and still count as returning to the loop head, so the code after the loop owned a cell that someone else owned too. In both cases below, a program verified `result == 5` where the compiled C returns 7.

**An open resource.** Inside `with (cell(p)) { ... }`, a pass could give `*p` away. An open resource stays listed beside its exposed body, and the comparison expanded it, so it supplied the missing `*p`. The two states must now own the same open resources, and the rest is compared without them. Three places that match checked evidence to a state do the same; no false proof is known through those.

**A cell moved into a kept resource.** A pass could move `*p` into a `buf(h)` it keeps. The first comparison uses nothing up, so `buf(h)` answered for itself and for `*p`, and the count that follows left memory out. Each owned range left at the loop head must now come out of what the pass has left, and is used up there. A range that a call split is put together from its pieces. A pass may still end with extra cells. This one needs no `with`, and C++ and Rust had it too.

A proof can be newly refused if a loop makes one pass, that pass gives a cell away, and the invariant does not show that the pass leaves the loop. For `while (i < 1)`, stating `0 <= i` as well as `i <= 1` is enough.

Tests: six mdtests that master accepts and must refuse, one of them C++; three accepted twins; a Rust import test with both answers; and two scaling tests.

`scripts/check.sh` and Clippy pass on this commit.

The 105 scaling tests that name loops, the back edge or the two new comparisons pass, nightly ones included. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
