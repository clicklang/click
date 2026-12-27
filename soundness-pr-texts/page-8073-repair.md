# Repairing the proofs #8073 broke

**Recommendation:** take aef7dfb08a. It restores the correct proofs we found broken, at under 1% more work, and none of the false claims we tried verify.

**Two things for the user to decide**
1. **A wider build rule.** `build_support/search_boundary.rs` limits which functions may register a whole resource. The verifier-design rules say not to widen that list just to get past a failure. This repair adds one entry: when a proof assumes a composition fact (for example, the body of a resource it just opened), that body is registered. No lookup can reach it. It costs 12 units per part of the body, once; later changes file only the difference. The cost doesn't grow with unrelated memory (measured with 32 to 2,900 parts). Test: `opened_bodies_are_filed_once_beside_an_unrelated_composition`.
2. **Three old scaling tests** fail on master and here because their setup never registers the memory they query. Lane 21 has the setup edits; no assertion changes.

**What broke.** #8073 gave each equality graph its own memory index and stopped re-synchronizing after every tactic. When a step prepared its result in a separate copy, the receiving graph was never told. With `p == q` and `*q` owned, `*p` could then be refused after a branch, a fold, a loop exit or an opened resource.

**What the repair does**
- A lookup applies the changes its graph missed, once, and keeps the result.
- Loop exits, opened bodies, accepted steps and folds at function exit pass on their changes.

**What it reverses from #8073.** One rule only: a lookup may again bring a graph up to date. It reads just the changes since the last version that graph holds, and it still never registers a whole resource. #8073's own scaling tests pass unchanged, except the two in item 2 that it broke. Of all the nightly scaling tests, none newly fails and 3 that fail on master now pass.

**Results**

| | master | repair |
|---|---|---|
| Branch, join and exit programs that the last good build accepts | 18 of 36 | 36 of 36 |
| Red-black size proofs | not run | 47 of 47 |
| cJSON (lane 1, on 8cb32e374b) | 32 of 33 | 33 of 33 |
| My 18 false claims | 0 accepted | 0 accepted |
| Lane 20's 1,889 new false claims (on 8cb32e374b) | not run | 0 accepted |
| 395 existing files | – | none newly refused, 4 newly verify |

8cb32e374b differs from aef7dfb08a only by the function-exit fold fix.

Of the 395 files, 286 verify on both and 105 fail on both in my setup, so those 105 say nothing about the repair.

**Cost** in work units: red-black +0.8%, C++ +0.8%, examples +0.3%, Rust +0.2%, Bitcoin 0%. 30 files rise by more than 2%, all under 56,000 units; the largest rise is +6.4%. cJSON is 0.04% cheaper (8cb32e374b). CPU time was 162 s against 149 s, but the almost identical 8cb32e374b took 147 s, so I read that as noise.

**The alternative**, publishing at every join, exit and call, still missed 11 shapes in my trial, so I didn't finish it.

**What still fails**
- **One correct program that master accepts is refused:** reading `c->w` after `free(m)` when only `b->w` is viewed and `c == b`. The last build before #8073 refuses it too. Way round: view `c->w` instead; I checked that this verifies. Cause not yet known.
- **`in += n`** (from #8077) was still refused when last checked, on 3b58bfe3d1.
- **Five other nightly scaling tests** fail on master too. Lane 21 has repaired two of them separately.
- **One new raise-lower mismatch,** in my new test break_after_a_call_keeps_memory_owned_under_an_equal_name. Master has 20 of that kind. Cause not traced.

**Not done:** the rest of nightly on this commit, Rust versions of the join programs, and three C++ ones that had no checked-in import. Lane 13's full run takes a few hours, and I asked lane 1 to recheck cJSON on this commit.

The gate and Clippy pass on aef7dfb08a. The gate goes over its ten-minute budget on this machine, with two build jobs.
