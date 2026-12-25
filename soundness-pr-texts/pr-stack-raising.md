Title: Keep large term forms off the recursive raising stack

Raising a kernel term back to Surface syntax recurses through `raise_kernel_term_dispatch`, whose frame held the values of every term form: 90 KB per level. `nested_fold_match_call_surface_work_ignores_unrelated_locals` had 34 KiB of its 8 MiB stack left, so a small unrelated field could overflow it.

The first commit moves the 12 larger arms, unchanged, into functions of their own. The second boxes each side of a raised `and`, `or` or `implies` as it returns, instead of copying the proposition several times into the recursive frame. That test now needs 4,397 KiB, and `nested_propositions_synthesize_with_small_frames_and_linear_work` needs 46% of its 1 MiB thread, down from 96%. The tests are unchanged.

Most of the diff is moved code.

Checked with `scripts/check.sh`. Verification time on the rbtree, string-get-size and Adler proofs did not change measurably. The nightly suite was not run.

(+ the usual attribution footer)

This can go in one PR with 763cae0156 or as a second one; they touch different files.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
