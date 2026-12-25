Title: Forget a large run whole when a call's place in it is unknown

Design check
- Part: memory transitions in symbolic execution, call havoc (fast)
- Why this part: every call step runs it; the change removes per-element work and adds no reasoning
- Fast: no new index or fact read; one check per written range per selected run. Scaling test a_call_over_a_constant_range_does_not_visit_the_elements_of_a_run, 256 to 2^29 elements, six cases
- Slow: not touched
- Fact-stable: no lowering change; the audit's outcomes match master's
- Failure: a forgotten value shows as an ordinary unproved goal

After a call, a caller's array of more than 64 elements was checked element by element when the callee's range was at a symbolic offset, named through another pointer, or one of several. Time and memory grew with a constant in the contract: `g(z + n)` ran out of budget at `owns z[0..300]`, and two owned ranges panicked at 2,000,000 elements. Now the whole array's cached values are forgotten when a range cannot be placed, and those from the first written element to the last when several are. This only forgets more.

Cost: some proofs that closed unaided need one `have`. With `10 <= n` and a call `g(z + n)`, `z[5] == v` closed unaided at the sizes tried from 65 to 200 elements; it now needs `have z[5] == v;` after the call. No existing fixture or example changed.

Full local gate: 20 Rust import tests need tools not installed locally; two timeouts pass when run alone. The full nightly was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
