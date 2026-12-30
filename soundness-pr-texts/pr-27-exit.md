# Report an unopened returned resource as a refusal

A function that returns a control owning an authority it just made is refused: `Requires owns authority(R(p))`. With any `ensures` in its contract, even `ensures result == result`, the message was an internal error instead: `contract closing could not construct the postcondition's entry and exit views`.

The closer now says which claim it was closing and `could not expand the resources held at return`, the text the return check already uses, and reports an incomplete proof. The other causes of that internal error stay internal errors.

Design check
- Part: closing of postconditions (fast)
- Why this part: only the report of an existing refusal changes
- Fast: no new read or scan
- Slow: not touched
- Fact-stable: no lowering change
- Failure: `could not expand the resources held at return`

Tests, on this change together with three other small ones (each PR's own CI runs it alone):
- `scripts/check.sh`: 11,657 tests and 5 more pass; Clippy and `rustfmt` pass on this head.
- About 5,370 mdtests, examples and design files compared with master a8944eca49: no existing file lost.
- Raise-lower and fact-stability audits: no new entry.
- Not run: the full nightly suite. Of 695 nightly tests picked, 693 passed; the other two, `mixed_width_owned_entry_work_is_independent_of_segment_length` and `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic`, fail on master too.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
