Title: Join branch arms whose calls write different memory

`click verify` refused a correct function when the two arms of a `branch` made calls that may write different memory, for example `if (c) { hide(&a); hide(&b); } else { hide(&b); hide(&a); }`. It reported the arms as disagreeing about the size of a memory block.

The "block" was a marker that a call leaves in the memory. Its size is a fingerprint of what the call may write, and both arms number their calls from the same count. The join now keeps such a marker with no write set. Real storage must still agree, and the joined memory has a fresh marker of its own, so no value from one arm survives the join.

- Verifier work: none added per step; only keys that differ between the arms are visited, as before.
- No existing proof changes, and no program is known to be newly refused.
- Tests: one unit test, one mdtest that verifies, and one that must still be refused (a value that one arm may have changed).

Checks: `scripts/check.sh` on master e3e13af0e9 passes (11,238 unit tests and the 5 fixture groups). The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
