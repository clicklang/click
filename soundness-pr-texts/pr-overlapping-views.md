# Report overlapping `views` clauses as unsupported, not as an internal error

A contract that views a resource and also its contents was refused with an internal error:

    views list(a);
    views *a;

Both clauses supply a view of `*a` at entry, so no single view could be borrowed for the second clause, and the refusal was classified as a broken invariant. The same happened for two viewed resources with the same contents.

The contract is still refused. The error is now `unsupported` and says that more than one `views` clause covers the memory. Nothing new is accepted.

Design check
- Part: neither; only the refusal changes. One indexed lookup of the refused clause's own view occurrences runs on the failure path.
- Fact-stable: no lowering change.
- Failure: "more than one `views` clause of the contract covers `views *a`. Keep only one of them."

Regressions: `mdtests/a_resource_and_its_contents_are_not_both_viewed.md` and `mdtests/two_viewed_resources_do_not_share_contents.md`.

**Checked.** `scripts/check.sh` passes. Clippy is clean. On the 695 files in `design/` and `examples/`, no verdict or message differs from `master`.

**Not run.** The nightly suite and the audits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
