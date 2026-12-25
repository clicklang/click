Title: Type a raised vector field from its load

```text
Design check
- Part: elaboration of raised Surface terms (`enum_program_value_type`) (fast)
- Why this part: it decides whether a read is a spec value, and already does
  so from the load for every other typed read
- Fast: one match on the term in hand; no lookup or scan
- Slow: not touched
- Fact-stable: reads the declared type in the term, no facts; the
  fact-stability audit finds no failure on the new fixture
- Failure: unchanged for every other form
```

Click could not read back its own facts about a vector in a struct's field:

```rust
pub fn count(x: u32) -> usize {
    let mut log = Log { entries: Vec::new() };
    log.entries.push(x);
    log.entries.len()
}
```

`click audit raise-lower` reported eight unlowered facts and goals here, and one
for a struct passed by value: "internal error: elaboration could not type this
algebraic term". Click writes a field of a named local struct with no
`field_type`, and elaboration looked only there. It now also takes the declared
type from the read's load.

No effect on verification or expansion was found: the same facts written by hand
were already accepted.

## Tests

New fixture `design/charon-trial/vector-fields` and a nightly test that runs the
raise-lower audit on it. Master fails 9 of 37 facts, this change none.

Run:
- `scripts/check.sh`: passed, 11,121 tests.
- The default `rust_import` suite: 92 passed.
- 16 `rust_import` tests on vectors, owned generics, drops and value sizes, nightly
  ones and the new one included: passed.
- Raise-lower audit before and after: `design/charon-trial` with the new fixture,
  13,410 facts, 67 failures before and 58 after, the nine being the fixture's;
  `examples`, 42,628 facts, none before or after.
- `cargo clippy --all-targets -- -D warnings`: fails on five errors, in
  `tests/rust_import/generic_layouts.rs` and `src/surface/tests/expansion_tests.rs`,
  which this change does not touch. Run with the struct-holding-a-vector fix
  also applied.

Not run: the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
