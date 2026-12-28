# Give back the part of a joined range that a contract or resource asks for

- After a call takes `a[0]`, what is left of `a[0..j + 1]` joins the cell beside it into `a[1..j + 2]`. A contract that returns `a[0..j + 1]` and `a[j + 1..j + 2]` separately was refused with a missing resource. It now verifies.
- The same now works when the joined piece is held under another name for the block, such as `a` where a resource says `p->d`.

This lands after the fix for #346 and related holes, because without that fix both changes make an existing hole easier to reach: after a `with`, a cell the resource had taken could still be counted as separate. The known programs that used that hole are refused.

```text
Design check
- Part: resource checking (fast)
- Why this part: every return and fold hands ranges back through this walk, and the refusal came from it.
- Fast: no new lookup. The walk cuts the piece it had already selected, compares that piece's bounds with the request's, and ends. `cutting_the_last_piece_of_a_request_follows_only_its_pieces` measures 16 to 256 unrelated owners and later pieces, and 4 to 32 pieces used.
- Slow: unchanged
- Fact-stable: lowering is not touched.
- Failure: the existing missing-resource message.
```

Four regression programs: two that verify, and two that are refused (a joined piece can't supply a cell twice; a cell that a grown resource took isn't kept). `scripts/check.sh` and Clippy passed before the latest merge with master. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
