# Read fields and shifts in generic resources as written

A generic resource could state something other than what it says when its type argument had the name of a field or a value: `p->T`, and the last `T` of `Box < T >> 1`, were taken for the type parameter `T`.

In the pass that binds each name of a generic contract to its declaration (`contract_bindings.rs`):

- `->` begins a type only after a list of types, `(T, T) -> T`, after a lambda's `|`, or after the parameter list of a Rust or C++ signature. Anywhere else it reads a field.
- `>>` closes lists of type arguments only when two are open, so `x < T >> 1` is a comparison with a shift.
- The colon in `Point { x: T }` and in a named clause, `ensures h: T == 0`, begins a value.

Nothing correct is known to be lost: 2,086 random true programs with generic resources and C++ class templates still pass, and 1,887 false ones are still refused.

Tests: three examples in `mdtests/` (true ones accepted, one false one of each kind refused) and three unit tests for Click resources and Rust contracts. The Rust rules are tested on the binding only, not by verifying a Rust program. The gate passed on `58c23e2643` (11,564 tests); after that only `master` was merged in. The nightly suite was not run.

Design check
- Part: parsing, before the verifier (neither fast nor slow)
- Why this part: a name is bound once, where the contract is declared
- Fast: one pass over the contract's tokens, with a stack of open lists; the scaling tests in `src/scaling_tests/surface/parser/contract_bindings/` are unchanged and pass
- Slow: none
- Fact-stable: reads no facts
- Failure: none of its own; a claim that is not proved is reported as usual

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
