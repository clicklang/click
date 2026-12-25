# Find the spelling of a separation proved inside the same `have`

A proof that states a footprint separation inside a `have` and then uses `close()` there to carry a read across the write stopped with "kernel proposition has no recorded Click surface form". The same proof verified with the separation stated outside the `have`.

A fact proved inside a `have` is recorded with that scope's facts. The search that carries reads looked for spellings only among the state's facts. It now looks in the scope's facts first, as other searches do. True proofs of this shape verify, and false claims get the ordinary "could not establish".

**Tests**
- `rust_separation_proved_inside_a_have_carries_a_read_across_a_write` covers a true claim and a false one. It fails without the change and passes with it.
- One proof of this shape was expanded and verified again.
- 143 small Rust loop programs, compared with master: one more true proof verifies, nothing else changes verdict.
- `scripts/check.sh --no-fail-fast` passed (11,014 tests).

I found no C program that reaches this search, so the test is in Rust.

**Not run:** the C++ suites (they need LLVM 19.1.7, this machine has 19.1.1) and the full nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
