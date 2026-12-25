Design check
- Part: raising terms for goals, diagnostics and expansion (slow)
- Why this part: only what Click prints was wrong; no rule or lowering changes.
- Fast: not touched.
- Slow: the existing raising budget; one constant-time check of the element type per step, and no new search. Expansion writes `byte_offset(&v, 8)`, which the reader already accepts.
- Fact-stable: no lowering change.
- Failure: a byte that still has no spelling gives the message it gives today.

Inside a class template, Click does not know the size of a type parameter `T`. The code that writes proof terms and the code that writes messages both took the step of a `T *` as 8 bytes. Messages and goals therefore named the wrong place, or no place.

| Case | Before | Now |
|---|---|---|
| byte 8 of a generic `v`, goal in the error | no Click spelling | `load<uint8>(byte_offset(&v, 8) as (uint8 *))` |
| the same byte in the `goal:` line | `v[1]` | `*((char *)&v + 8)` |
| the first 8 bytes of `v` | `memory(v)` | `memory(((char *)&v)[0..8])` |
| byte 8 of `this->value` | no Click spelling | `byte_offset(&this->value, 8)` |

This was not a soundness problem. The reader refuses `&v + 1` and `(&v)[1]`, and `memory(v)` has always meant the whole object.

Both places now treat the step of a type parameter as unknown, and a constant distance into a generic value or field is written as a byte offset.

Not changed: the `goal:` line for a byte of a generic field still prints `*<pointer A>`, and the raise-lower audit still reports one difference for an explicit `(&v as (uint8 *))[0..8]` range. Both happen on `master` too.

Tests: three failing C++ examples, with recorded imports, check the messages. The full gate passes. The expansion audit has no site or claim failures on 569 sites in 136 generic files. Verify output on 133 generic files was unchanged. The Rust and nightly suites were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
