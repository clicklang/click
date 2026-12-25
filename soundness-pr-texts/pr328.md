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

True claims about individual bytes of a borrowed value whose size is known only from a `requires`, such as `viewable((p as (uint8 *))[1..2])` when `sizeof(Option<T>) == 2`. There is no remedy yet. Claims about `*p` still verify.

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

On 4b038b5e5d, which includes 388d980d42 (`claude/soundness-05-returned-by-a-call`):

- Gate: all 11,133 tests passed. Scaling tests: all 2,367 passed.
- Nightly `rust_import`: 584 of 590 passed. The six failures are not from this change, and later master commits repair five of them: three `Stack::pop` tests (#7969) and two `parity` tests (#7968). `charon_generic_trait_instances_refine_their_interfaces` still fails on master 0d2d2100b2.
- 50 claims about the bytes of borrowed Rust values: 24 false ones that master 7cd2653e01 accepts are refused. Four true ones it accepts are refused, all of the kind under "What stops verifying".
- Clippy refuses one line, in `src/surface/tests/expansion_tests.rs`, which this change does not touch. It stops that crate's lint there.

Not run: the other nightly suites, the fact-stability audit on this head, and a speed comparison. An earlier head without the unwritten-bytes check had the same audit counts as its base, with 0 failing.

## Design check

- Part: memory (fast).
- Why this part: a block's size is fixed when the block is declared.
- Fast: declaring a block reads only its type. The initialization check looks up the block and the cell by address, and seeks to the block's first unwritten object. A store of a whole value visits the unwritten objects of its own block, and removes them. Scaling test as above.
- Slow: not touched.
- Fact-stable: reads no facts.
- Failure: the existing "no checked source proof was constructed for `viewable(...)`".

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
