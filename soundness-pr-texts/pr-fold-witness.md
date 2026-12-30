# Name the `let` pointer a fold cannot determine

A `fold` finds a resource's `let` pointer only from a stored integer word (`word == address(w)`) or from a resource held for it. For any other `where` clause it stopped with "fold body requirement has no source spelling", which did not say what was missing. It now names the pointer and those two places. Other causes keep the old text. What a fold accepts does not change.

Design check
- Part: resource fold checking (fast), failure path only
- Why this part: the kernel knows which witnesses had no origin
- Fast: reads the witnesses of the one body being folded, only after the fold has failed
- Slow: no new search
- Fact-stable: no lowering change
- Failure: "`fold(d(b))` cannot tell which pointer `w` is; ..."


Tests: `scripts/check.sh` and Clippy pass on master 75ebbf8352, and Clippy and `rustfmt` on this head. Two mdtests: the new message, and a fold of a body that names the stored pointer itself. Not run: audits and the nightly suite; only the text of a refusal changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
