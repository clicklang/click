The deterministic work of one proof depended on what other threads were verifying, so `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic` failed at random on `master`.

The table of pure applications (`representation(...)` and the like) is shared by the process. When a live equal entry came from another thread, comparing its algebraic argument key walked the whole key and charged a unit per node. With no such entry, or one from the same thread, the comparison charged nothing.

The comparison no longer charges. Building the key still does. `BlockIdentity::intern` already follows this rule: the charge depends only on the value, never on what another verification interned.

```text
Design check
- Part: term interning (fast)
- Why this part: every proof interns applications; this changes what one lookup charges, not what it does
- Fast: same index as before, the bucket for the application's fingerprint; no new read. Test: interning_an_application_charges_the_same_when_another_thread_holds_it, depths 8, 32, 128
- Slow: not touched
- Fact-stable: no facts are read
- Failure: no message changes
```

**Tradeoff.** The walk still happens when another thread holds an equal application, so its time is real but no longer counted towards a work limit.

**Tests.** The new test has another thread hold an equal application and compares charges. Without the change it fails at depth 8 (176 units against 145). The flaky scaling test failed 7 of 10 runs before and 0 of 10 after.

**Not fixed.** Counts are still not fully identical: over 24 runs of that scaling test no number moved by more than 3 units, against about 20 units of room. In a traced run the remainder was all in one memo keyed by term id (`shared_value_reading`), at most 1 unit per proof; it is left as is.

Checked with the local gate, Clippy on all targets (one lint waived for an error already on `master`), and the unit and scaling suites: 12,541 of 12,544 passed, and the 3 failures also occur without this change. The nightly audits were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
