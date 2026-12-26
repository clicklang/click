**Title:** Give a borrowed value of unknown size a block of its own size

Click gave a borrowed local or parameter eight bytes of storage when it did not know the size of its type. In a generic Rust function, this let a proof show that bytes outside the value are readable:

```rust
pub fn t<T: Copy>(mut a: Option<T>, y: Option<T>) { let p = &mut a; *p = y; }
```
```
fn t<T>(a: Option<T>, y: Option<T>) {
    requires sizeof(Option<T>) == 2;
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    have viewable((p as (uint8 *))[2..3]) by { close(); }
    step_until(function.exit);
    close();
}
```

The value is two bytes, so byte 2 is past its end. Without the `requires`, `[0..8]` verified too. No false function contract is known to have followed from this.

The block is now `sizeof` the type, which is what the value's ownership already covered.

A call that lends such a value has to know that it is initialized. It counts as initialized when its block was declared for that type, holds a recorded write or a known value of it, and has no bytes recorded as unwritten. A store of the whole value clears those records.

A callee can borrow part of a fully written value of unknown size, for example `(p as (uint8 *))[8..sizeof(Option<T>)]`; one unwritten byte anywhere in the value refuses it. If a call takes some of the value's bytes and hands them back unwritten through its result pointer, the original value no longer counts as whole, even when the caller learns only later that the two pointers are equal. No C, C++ or Rust program is known to reach that second case; a kernel test covers it.

## What stops verifying

A true `viewable(...)` claim about the bytes of a borrowed local or parameter, when only a `requires` gives the value's size and the claim is about the first eight bytes. With `requires sizeof(Option<T>) == 2`, that is `viewable((p as (uint8 *))[1..2])`, `[0..1]` and the whole `[0..sizeof(Option<T>)]`.

In the function that declares the value there is no way round. The other uses verify as before:

- A call that lends the value, or some of its bytes (`views (p as (uint8 *))[1..2]`), is accepted with the same `requires`.
- The callee, holding `views *p`, can prove `viewable((p as (uint8 *))[0..sizeof(Option<T>)])`. It cannot prove `[1..2]`, and could not before this change.

No proof in the gate, the examples or the Rust trials makes such a claim.

## Other languages

- **C** has no types of unknown size, so nothing changes. The C examples, and the mdtests that contain cJSON code, verify as before.
- **C++**: a template local of type `T` would get the same block, but every way tried to borrow one is refused at import.

## Size

Source: 4 files, +84 −1. Tests: +329.

## Tests

- `a_borrowed_rust_value_of_unknown_size_has_no_assumed_bytes`: a parameter, a local, a control of known size, and calls that borrow the value.
- `a_partly_unwritten_value_of_unknown_size_is_not_whole`: eight written bytes do not make a value whole while others are unwritten. This is a kernel test because no program is known to reach the case.
- `a_value_of_unknown_size_reads_only_its_own_unwritten_objects`: scaling, with 4, 32 and 256 unwritten objects elsewhere.
- `a_whole_rust_value_of_unknown_size_lends_its_tail`: a callee takes the tail of a whole value, and is refused when one byte of it is unwritten.
- `unwritten_bytes_returned_through_a_result_leave_the_taken_value_partial`: a kernel test, with the pointers' equality learned before or after the call.

No existing test was changed.

## Checks

On 135f846cf7, compared with its base 767dd17435 (`claude/soundness-04-with-number-10`):

- Gate, with Charon: 11,192 of 11,195 passed. The other three are not from this change:
  - `mdtests`: two of the base's own tests fail in it, `bytes_written_again_are_returned_under_a_name_equal_at_one_offset` and `unwritten_bytes_are_not_returned_under_a_name_equal_at_one_offset`, on an assertion in `memory_reasoning.rs` about separations (#7985).
  - `reading_storage_named_by_a_neighbour_visits_only_its_own_line` fails with the same numbers on the base.
  - `charon_core_methods_verify_against_their_library_contracts` timed out at 30 s; alone it passes in 12.1 s.
- Clippy: clean.
- 50 claims about the bytes of borrowed Rust values: the base accepts 24 false ones, and this change none. It refuses four true ones that the base accepts, all of the kind under "What stops verifying".
- 277 sidecars under `examples` and `design/charon-trial`: the same verdict as on the base.
- Fact-stability audit: the same `differs` (1) and `refused` (242) lines as the base.
- Speed: no measurable difference. Functions that borrow 4 to 32 generic parameters: work −0.2%, 2.63 s to 2.57 s. 22 Rust examples and trials: work +158 of 8.6 million, 10.44 s to 10.65 s.
- Nightly `rust_import`, on the earlier head 4b038b5e5d: 584 of 590 passed. The six failures are not from this change.

Not run: the other nightly suites, and the nightly `rust_import` on this head.

## Design check

- Part: memory (fast).
- Why this part: a block's size is fixed when the block is declared.
- Fast: declaring a block reads only its type. The initialization check looks up the block and the cell by address, and seeks to the block's first unwritten object. A store of a whole value visits the unwritten objects of its own block, and removes them. Scaling test as above.
- Slow: not touched.
- Fact-stable: reads no facts.
- Failure: the existing "no checked source proof was constructed for `viewable(...)`".

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
