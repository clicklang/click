# Keep a view a loop opened from outliving its resource

A loop body reads what its function keeps through views. When the body opened such a view and left by `break` or `goto`, the exit dropped the function's own copy, which its owner supports, and returned the opened one, which nothing supported. Consuming the owner no longer ended the view, so a function could read memory after giving it away, or beside a thread writing it. `result == 0` verified for a program that returns 6.

A view now leaves the loop only when a loan names what it depends on, or when an owned resource held it. Opening an owned resource already records the second. Otherwise the function keeps its own copy.

This reached `unfold`, `observe` and `with`, nested loops, loops with no `views` clause, and safe Rust.

**Design check**
- Part: resource exchange at a loop's exit (fast)
- Why this part: every loop that declares resources returns them here
- Fast: per changed fact, its entries by exact fact; per view, its loan and its mark by occurrence. The scaling test `a_lent_view_leaves_no_loop_and_is_told_without_a_scan` runs 4 to 256 unrelated views and owners with constant work
- Slow: none
- Fact-stable: no lowering change; the audit has 0 failing
- Failure: the later read says ``missing resource fact `views p[0]` ``

**Two exits that agree no longer look different.** Two exits that disagree on a local were compared after storing that local into a scratch state, which dropped views an owner supports, so equal exits looked different. Loops with two breaks were refused whenever the function owned a resource it had a view of, and the change above would have made that common. The comparison now uses what the successor holds.

**Cost.** After the loop, a proof that read through a resource opened inside another must open or `observe` it again (`a_resource_is_observed_again_after_a_loop_that_opened_it`). No proof in `design/` or `examples/` and no existing mdtest changed verdict.

**Checks.** Mdtests, Clippy, and the raise-lower audit (48 failing, as on `master`) on this head. Unit tests, docs and the fact-stability audit ran before the last merge. Not run: the nightly suite and the expansion audit. The `with` form was checked by hand and has no test.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
