Title: Apply an operator outside the evaluator's recursive frame

The kernel evaluates a nested expression recursively. `finish_binary_paths` waits on the stack while the right operand is evaluated, and its frame also reserved room for the values of every operator it applies afterwards. That made one level cost 32 KiB, so `click_negation_handoffs_retain_integer_operands_without_exports`, 256 levels deep, had about 10 KiB of its 8 MiB stack left. Adding one small field elsewhere overflowed it.

This moves the operator code, unchanged, into `apply_to_right_paths`, which is not inlined and runs once the operand has been evaluated. The frame falls from 21,344 to 9,968 bytes, and the test has 2,854 KiB left. The test is unchanged.

Most of the diff is indentation; it is easier to read ignoring whitespace.

Checked with `scripts/check.sh`. Verification time on the rbtree, string-get-size and Adler proofs did not change measurably. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
