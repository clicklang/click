# Keep the internal Rust name where an expansion needs one identifier

Since #8173 an expansion spells every whole imported Rust name as its path. Two places in the grammar take one identifier: the tag after `struct` or `union`, and the name after a file qualifier. There the expansion no longer parsed (`struct recursive_drop::Node*`, `"resumed.rs"::adler_resumed::resumed.local(3)`), and three live Charon tests failed. `spell_names` now keeps the internal name directly after `struct`, `union` or `::`, as before #8173. Every other place still prints the path.

Design check
- Part: expansion printing (slow)
- Why this part: it only changes how a finished expansion is written
- Slow: no new search; one look at the previous token; expansion writes the internal name in those two places
- Fact-stable: not lowering; reads no facts
- Failure: none added

Tests: a gate unit test covers a path position and both identifier positions. The three live tests, `charon_stack_transport_repairs_expand_and_replay`, `charon_vector_loan_proofs_expand_and_replay` and `charon_adler2_resumed_client_tools_check_all_original_bodies`, pass again. On master f52c89c422 plus this change, `scripts/check.sh` and Clippy pass, and so do the 113 live Rust tests about expansion, tools and replay. Not run: the rest of the live suite, the nightly suite and the whole-corpus expansion audit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
