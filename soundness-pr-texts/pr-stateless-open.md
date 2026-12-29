# Open argument-only resource bodies at an empty memory

`click verify` crashed with "a state at no state has no memory or point" on some correct programs where a call takes a resource whose body depends only on its arguments and the caller holds a folded resource at an address displaced from that argument. The step that works out which memory such a body covers opened it without a memory, but a read inside the body asks for one. It now opens the body at an empty memory. The mdtest `a_call_keeps_a_folded_resource_displaced_from_its_argument.md` is one such program.

Also adds a nightly test that `impl<T> Drop for Pair<T, T>` is refused while the generic contract verifies, a follow-up to #8196.

Design check
- Part: footprint comparison at a call (fast)
- Why this part: it repairs an existing step; no reasoning is added
- Fast: no new read or index; the same body is opened as before. No scaling test added; an existing one is adapted
- Slow: none
- Fact-stable: no facts are read; the audit was unchanged
- Failure: the crash is gone; refusals read as before

Checks: `scripts/check.sh` (11,489 tests) and Clippy pass on master 88fd73790f, and so does the new nightly test. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
