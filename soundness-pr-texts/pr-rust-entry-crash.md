In an imported Rust function, a proof line such as `reveal(old(same(statement(0).call(0).result)))` crashed the verifier: a call has no result at the function's entry. It is now refused with an ordinary error.

When a program point's state was not in scope, comparison elaboration kept typing the inner expression without recording the point it was read at. Lowering and elaboration then disagreed about the clause, which hit an internal consistency check. The seven fallbacks in `comparison_elaboration.rs` now pass the selected point along. Only imported Rust is known to crash; C does not crash on the same lines.

For a scalar the error names the missing result: "has no recorded non-void result at `function.entry`". For an enum value it is less specific: "algebraic values at unresolved program points are not supported in this slice".

Checks run, before the last merge of master (that merge is left to CI):
- `scripts/check.sh` passes (11,003 tests, then the 5 fixture tests).
- The new nightly test `a_call_result_is_refused_in_a_definition_opened_at_entry` passes. It covers a scalar and an enum.
- Not run: the full nightly Rust import suite on this change, and the other nightly tests.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
