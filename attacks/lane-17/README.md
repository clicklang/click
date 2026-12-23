# Allocation attack programs (soundness hunt, lane 17)

Kept for reference on this branch only; not part of the test suite, and not
meant to be merged. Run one from this directory with `click verify NAME.click`.

Results were taken with two builds:

- **master**: `037cbc69`
- **#72 branch**: `claude/soundness-17-resource-moments` at `5e56d9b8`

"Wanted" is what a sound verifier should do. "False step" means the function's
own claims may be true, but the proof uses a false intermediate fact.

## #72: a `separate`/`contains` fact outlives a change in what it covers

All of these verify on master and are refused by the #72 branch. Wanted: refuse.

| Program | What is false |
| --- | --- |
| cka5 | Smallest form: `*n` becomes 2, so `vec(n, d)` grows; `ensures separate` |
| cka1 | The same, through a branch |
| cka2, cka3 | The same, with the fact passed through a theorem |
| ckb1 | The same, inside a predicate |
| chb1 | Unfold, change the length, fold again |
| chb3 | A recursive list that gains a tail |
| chd2 | A resource nested in another |
| chd5, chi1, chi2 | The length is passed to a nested resource (`*n`, `n->len`, `n[3]`) |
| chd6 | The length is in the range's base address |
| che5 | A guarded clause under `forall` |
| chk1 | A quantity (`owns *n of cell(d)`) |
| chc3 | Its `ensures` is false; its `have` with `at(...)` is true. Uses `chb1.c` |
| bya0, bya1 | `ensures 1 == 0` |
| bya2, cgc1, cgd1 | `ensures result == 9`; the function returns 7 |
| bwa0 | `ensures` that a range is separate from itself |
| bva4, bva5, bva7, bwb0, cda1 | False step: a stale or false `contains`/`separate` |

## True claims the #72 branch no longer accepts

Verify on master, refused by the #72 branch. Wanted: verify. Each needs the
fact proved again, or stated with `at(...)`.

| Program | Why it is true |
| --- | --- |
| cha3 | Only a local is written |
| cha6 | Only an unrelated cell `*r` is written |
| cka4 | `*n` is changed and then set back to 1 |
| che9 | The fact is a loop invariant; only the local `i` is written before the loop |

`che8` is `che9` without a `decreases` measure. Both builds refuse it, master
only for the missing measure, so it is not evidence by itself.

## False claims under other rows

Wanted: refuse. All but `ava4` verify on both builds.

| Program | Row | What is false |
| --- | --- | --- |
| sa5, sa6, ceg0, ceg1 | #8 | A new block may have a freed block's integer address |
| aia5 | #95 with #46 | `mk` produces initialized memory from a bare `malloc` |
| ze1 | #86 | `result != p`, though `malloc` may reuse the freed address |
| avc1, avc2, bea4 | #83 | A folded resource still views freed memory; avc2 and bea4 read it |
| ava4 | #83 | The loop form. Verifies on master; the #72 branch refuses it |

## True controls

`bii2` (returns 5) and `bng1` (returns 0 or 5) verify on both builds. Wanted:
verify. An older master, `db0936f8`, refused them.
