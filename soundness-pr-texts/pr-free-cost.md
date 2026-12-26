# Settle what a free leaves held by the member that accounts for it

## Problem

A `free` or `realloc` must show that everything still held lies outside the block it retires. All pointer parameters share one block, so none of them can be ruled out by address. Each kept range was compared with every held resource, or with every composition on the path. One `free` beside 24 held `cell(p)` resources exhausted the budget of `step()`, and a series of frees inside an open resource grew about cubically.

## Change

The retired block was one owned range of the partition that also held the rest. So:

- a kept owned range that is a member of that partition in its own right misses the block;
- a kept view misses it when the owner recorded as supplying the view is shown to contain it, and the block is not.

Members held open by `with` are left out, because the block may be a piece of their exposed body. String literals, and ranges that path equalities may place in the block, are not settled this way either. Anything not settled goes to the existing full check, with the same refusal.

Partition queries (`proves_owned_resources_separate`) also ask exact members first, before the rest of their block.

## Design check

- Part: Resources (fast)
- Why this part: every `free` and `realloc` step must place each kept range outside the block it retires.
- Fast: per kept memory fact in the block, one exact-entry lookup keyed by the fact; for a view, one recorded-support lookup to its owner and one containment query. Open members are removed once per free, by one indexed removal per open scope. Scaling tests `freeing_beside_held_resources_asks_each_view_of_its_own_supplier` and `freeing_beside_owned_ranges_does_not_ask_earlier_compositions`, at 8, 16, 32 and 64.
- Slow: not applicable
- Fact-stable: lowering is not touched
- Failure: unchanged; an unsettled range gets the full check and its message

## Cost

Deterministic work units charged to the `free` steps:

| Program | Before | After |
|---|---:|---:|
| one free beside 8 cells | 93,689 | 15,925 |
| one free beside 16 cells | 363,621 | 31,645 |
| one free beside 24 cells | over 750,000 (refused) | 47,365 |
| one free beside 96 cells | refused | 188,845 |
| 16 frees while a resource is open, total | 454,721 | 7,641 |
| 32 frees while a resource is open, total | 1,867,439 | 21,067 |
| 8 frees beside a viewed pointer cell, whole tactic | 1,506,717 | 8,231 |

One free is linear in what is held. Each free still visits what is held, so the total for K frees can still grow quadratically in K.

## Checks

On master 1a66d52592:

- `scripts/check.sh --no-fail-fast`, with Charon and the C++ exporter: passed (11,239 + 5 tests). It took longer than its ten-minute budget on this machine.
- Both new scaling tests fail with the new check switched off.
- Verdicts compared with master on 14,273 generated programs and two sets of struct-copy programs: no difference. On all 8,991 mdtests, the only difference is the new `a_free_beside_many_held_resources.md`, which exhausted its budget on master.
- `cargo clippy --all-targets -- -D warnings` fails on `src/surface/proof/driver/claims.rs:4001` (useless `u32::try_from`), a line already on master and not changed here. With that lint allowed it passes.
- An independent review: 38 of 38 programs where a free must be refused stay refused, and nothing that verified before is refused.
- cJSON: 33 of 33 verify, with the same work (-53 units of 170 million).

Not run: the nightly suite, and the combination with #8027, which merged later (no textual conflict).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
