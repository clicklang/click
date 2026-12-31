# Do not take the bytes of a Rust enum or a type parameter as written

**Problem.** A clause such as `owns (p as (uint8 *))[0..8]` promises that every byte is written. Click let a function satisfy it with a stored `Option<u32>` or a value of type `T`. `*p = None` need not write bytes 4 to 7, and a `T` can be a struct with padding, so a callee that relied on the clause could read unwritten bytes.

**Fix.** Storing such a value, or holding one in a local or a by-value input, records the span of bytes whose contents Click does not know. The value itself still counts as initialized. A clause over its bytes needs `defined` evidence for each byte, or a call that wrote them (`memset`, `memcpy`, or a contract that produces them as written).

- **Loops.** A pass that puts such a value over bytes the loop head holds as written is refused. Declaring the memory at the value's type in the loop (`owns *p;`) is the way to write it.
- **At the value's own type.** In a loop, `views *o` at the value's own type asks for the value and not for its bytes, and `*b == old(*b)` is still found after a call between.
- **Generic C++ classes.** Click knows no byte offsets there, so the layout's own rule keeps the plain fields apart: after `value = v`, `count` in `struct Box { T value; int count; }` can still be lent.
- **Fills.** The second commit remembers which constant byte ranges a call wrote over such a value, so `memset(p, 0, 8); look(p);` still verifies.

## Design check

- Part: memory model and loop checking (fast).
- Why this part: every store of such a value changes which bytes are known, so each step must record it.
- Fast: the record is found by the object's address. At a loop's end only the records the body changed are read. Scaling tests: `stores_over_a_recorded_value_leave_no_record`, `a_store_does_not_walk_the_values_stored_beside_it`, `a_loop_end_asks_only_about_the_values_the_body_stored` (up to 4,096 unrelated objects).
- Fact-stable: no term changes; the record only refuses.
- Failure: "holds its range as initialized, but the caller has not initialized every byte of it", or "the loop body leaves memory uninitialized that was initialized at the loop head".

## What this refuses that is correct

1. A byte claim over an enum whose value does write every byte, such as `Some(7)` in an `Option<u32>`. Way round: `uninitialized(...)` in the callee's contract, or the clause at the value's own type.
2. Lending part of a generic enum as written. Same way round.
3. Bytes filled by a call whose length is `sizeof(T)`: only constant offsets and lengths are remembered.
4. Bytes filled before a loop cannot be lent as written in or after it until they are filled again.
5. A loop that fills a generic value and lends its bytes needs `owns v;`.

## Changes to existing tests

Each of these stated a byte claim that this change no longer accepts:

- `mdtests/cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md`: the helper `poke` takes its byte as `uninitialized(p[0..1])`. It was lent a byte of a `T`, which may be padding.
- `tests/rust_import/generic_layouts.rs`, `a_whole_rust_value_of_unknown_size_lends_its_tail`: the tail of an `Option<T>` can now be lent only as unwritten. The test checks that, and that lending it as written is refused.
- `src/kernel/functions/verified_call_initialization_tests.rs`, `unwritten_bytes_returned_through_a_result_leave_the_taken_value_partial`: asks whether the value is initialized at its own type, instead of as bytes. Its cases are the same.

## Checks

- 97 of 202 wrong programs aimed at such byte claims are accepted by `master` and refused here; none of the 202 is accepted. 30 of the 92 correct ones are lost, all of the kinds above.
- The fast gate passes on this head (11,726 tests); so do Clippy and `rustfmt`.
- `design/` and `examples/`: every file gives the same result as `master`, with no proof edited.
- Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
