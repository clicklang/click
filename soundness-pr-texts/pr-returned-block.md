# Treat a pointer a call returns as possibly the new block it was given

# Treat a pointer a call returns as possibly the new block it was given

Click refuses to compare a new allocation with a pointer that may have been kept from a freed one (#8122, #8127). It missed the new block in three cases:

- **A call returned it.** With `m = pick(n, c)`, where the contract says `result == n or result == 0` or nothing at all, `m == q` was accepted. So was `a[k] == q` after `a[0] = same(n)`. A call given a new block now has its result, or a record it returns, treated as possibly that block. A contract that names the older pointer, as `ensures result == q` does, still allows the comparison.
- **It was in a returned record.** `w = wrap(n); w.p == q` was accepted.
- **Its integer was read back at an unknown index.** `u[0] = (uintptr_t)n; u[k] == (uintptr_t)q` was accepted. A 64-bit read now counts as made from the pointers whose integers the last 16 memory steps may have left there.

`undefined-behavior.md` now lists the forms that are still accepted: comparing the two after conversion to floating point, comparing each with a third integer, and copying the pointer's bytes with `memcpy`. No false result is known for any of these forms, because Click still refuses to write through the older pointer.

The second commit accepts correct comparisons that were refused, for pointers and for their integers. The older pointer is now shown live by a viewed folded resource, by any of several held resources that name it, and by `owns allocation(q, 4)`, directly or inside a resource.

Design check
- Part: symbolic execution (fast)
- Why this part: each comparison and call decides whether it has undefined behavior
- Fast: the returned pointers are a set looked up by the compared pointer; viewed resources have a new index by pointer argument, and at most 8 of each kind are asked; an integer read looks back over at most 16 steps, for at most 16 reads. Tests: `returned_argument_checks_ignore_other_calls` (8, 32, 128), `a_fixed_number_of_resources_about_a_pointer_are_asked` (8 to 512), `values_an_integer_read_may_give_are_looked_for_in_bounded_work` (2, 32, 128)
- Slow: nothing
- Fact-stable: facts only allow or refuse the comparison; its term does not change
- Failure: the two existing refusals, unchanged

Measured before and after:
- 9,407 mdtests and 422 example and design files: no verdict changed.
- 2,100 random programs that pass, store and compare such pointers and integers: of 543 that should be refused, 117 were accepted before and none is now. Of 1,557 correct ones, 33 are newly refused and 117 were already refused.

Newly refused correct programs mostly compare a call's result whose contract does not say which pointer it is. The others store a returned record in a local, which makes later call results and reads count as possibly new, as storing the pointer there already did.

Tests: `scripts/check.sh` (11,314 tests), Clippy and formatting. `click audit fact-stability` has 0 failures on the 49 mdtests about new blocks and stale pointers. The nightly suite and `tests/rust_import.rs` were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
