# Update the packed-pointer round-trip test for typed rewrites

Since #8164, a rewrite no longer gives an unmasked word the provenance of the pointer that equals its masked value. A nightly test in `src/surface/proof/raise_lower_audit.rs` still expected the old goal and has failed since then.

The new behaviour is right: only the typed word carries that provenance. The test now reads the typed word and the rewritten pointer from the proof as written, and checks that searching the refused comparison does not bring the old goal back.

Only the test changes. It was run by name; the full nightly suite was not run.


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
