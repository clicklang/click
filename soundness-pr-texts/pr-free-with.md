# Settle an open member's views by the ranges it exposed

Follows "Settle what a free leaves held by the member that accounts for it".

A resource held open by `with` settles nothing itself, because the freed block may be a piece of its body. Its own views were therefore still compared with every composition on the path, so K frees inside one `with` cost quadratically more. The exposed body owns the same memory, so the owned range a view is of now answers for that view.

```text
Design check
- Part: Resources (fast)
- Why this part: every `free` must place each kept view outside the block it retires.
- Fast: one more exact-entry lookup per view, keyed by the owned range the view is of. Scaling test `freeing_inside_an_opened_member_asks_each_view_of_its_exposed_range` at 8, 16, 32 and 64; it fails without this change.
- Slow: not applicable
- Fact-stable: lowering is not touched
- Failure: unchanged; an unsettled view gets the full check and its message
```

32 frees inside one `with`, free steps: 1,882,976 units before, 31,140 after.

Checks: `scripts/check.sh` passes, and Clippy passes apart from one existing `useless_conversion` warning. No verdict differs from `master` on 14,273 generated programs. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
