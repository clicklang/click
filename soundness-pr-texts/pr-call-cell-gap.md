# Document that a call may leave a freed pointer in a cell

`docs/concepts/undefined-behavior.md` lists the places where a use of a freed pointer read back from memory is not refused yet. It left one out: a cell a call may write.

A callee that takes `*(b->p)` and its allocation, runs `free(b->p)`, and has `owns b->p` without stating the cell's new value leaves the freed pointer in `b->p`. The caller may then use `b->p`, for example in `b->p == 0`, which C leaves undefined.

With `views b->p`, or with `ensures b->p == old(b->p)`, the use is refused.

This only documents the gap; no code changes.

Tests: `scripts/check.sh --docs-only`. I ran the three contracts on current master: the first is accepted, the other two are refused with `use of a pointer into a freed allocation`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
