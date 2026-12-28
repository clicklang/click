# Treat a pointer a call returns as possibly the new block it was given

Click refuses to compare a new allocation with a pointer that may have been kept from a freed one (#8122, #8127). It missed the new block in three cases:

- **A call returned it.** With `m = pick(n, c)`, where the contract says `result == n or result == 0` or nothing at all, `m == q` was accepted. So was `a[k] == q` after `a[0] = same(n)`. A call given a new block now has its result, or a record it returns, treated as possibly that block. A contract that names the older pointer, as `ensures result == q` does, still allows the comparison.
- **It was in a returned record.** `w = wrap(n); w.p == q` was accepted.
- **Its integer was read back at an unknown index.** `u[0] = (uintptr_t)n; u[k] == (uintptr_t)q` was accepted. A 64-bit read now counts as made from the pointers whose integers the last 16 memory steps may have left there.

`undefined-behavior.md` now lists the forms that are still accepted. Among them: comparing the two after conversion to floating point, comparing each with a third integer, copying a pointer's bytes with `memcpy`, and converting such an integer back to a pointer when Click no longer sees where it came from. A `memcpy` form is known to give a wrong result with Clang.

This also accepts correct comparisons that were refused, for pointers and for their integers. The older pointer is now shown live by a viewed folded resource, by any of several held resources that name it, and by `owns allocation(q, 4)`, directly or inside a resource. A resource held `k` times shows it only when `k` is known to be positive.

```text
Design check
- Part: symbolic execution (fast)
- Why this part: each comparison and call decides whether it has undefined behavior
- Fast: the returned pointers are a set looked up by the compared pointer; viewed resources have a new index by pointer argument, and at most 8 of each kind are asked; an integer read looks back over at most 16 steps, for at most 16 reads. Tests: `returned_argument_checks_ignore_other_calls` (8, 32, 128), `a_fixed_number_of_resources_about_a_pointer_are_asked` (8 to 512), `values_an_integer_read_may_give_are_looked_for_in_bounded_work` (2, 32, 128)
- Slow: nothing
- Fact-stable: facts only allow or refuse the comparison; its term does not change
- Failure: the two existing refusals, unchanged
```

Correct programs newly refused: comparing an older pointer with the result of a call that was given the new block, as in `z = pick(n, r); z == r`, when neither pointer is known to be live or null. Storing a new block in a local record makes later call results and reads count as possibly new, as on master; this now includes a record a call returned. Any one of these fixes it:
1. Say in the function's contract that the older pointer's object is still there, as `views r[0..1]` does.
2. Say in the called function's contract which pointer it returns, as `ensures result == q` does.
3. Compare before the new block is made.

Measured against master e4eaa9afcd:
- 9,882 mdtests, examples and design files: only this change's own tests changed verdict.
- 1,000 random programs that pass, store and compare such pointers and integers: of 263 that should be refused, master accepts 57 and this accepts none. Of 737 correct ones, 17 are newly refused and 66 were already refused.

Before the latest merge with master: `scripts/check.sh` (11,337 tests), Clippy and formatting. Merged with master a430638ab4 together with the next change, `click audit fact-stability` had 0 failures in 1,013,853 checks. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
