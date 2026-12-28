# Accept a call whose contract claims a member of its argument

Click refused correct calls such as `field(q + 1)` with an internal error when `field` requires `defined(&q->c)` and the caller holds `q[0..2]`. #7886 caused this.

The call wrote its requirement with the argument cast to bytes, which means the whole allocation, so it claimed other bounds and didn't match. Clauses with `defined(p + i)` already keep the argument's own bounds. Those that claim a member's address now do too. An element past the held ones is still refused, and the error names the unproved claim.

The change is one function in `smart_closures.rs`. The kernel and lowering are unchanged.

Tests: `scripts/check.sh` (11,339 tests and the 5 that run apart) and Clippy pass on master 11bbb1953e. No other mdtest changes its verdict. Each proof in the new passing test expands and replays. Not run: the Rust import suite and the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
