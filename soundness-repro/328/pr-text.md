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

A call that lends such a value has to know that it is initialized. A value of unknown size is written whole or not at all, so it counts as initialized when the block was declared for that type and holds a recorded write or a known value of it.

## What stops verifying

True claims about individual bytes of a borrowed value whose size is known only from a `requires`, such as `viewable((p as (uint8 *))[1..2])` when `sizeof(Option<T>) == 2`. There is no remedy yet. Claims about `*p` still verify.

## Other languages

- **C** has no types of unknown size, so nothing changes. The C examples, and the mdtests that contain cJSON code, verify as before.
- **C++**: a template local of type `T` would get the same block, but every way tried to borrow one is refused at import.

## Size

Source: 3 files, +33 −1. Tests: +65.

## Tests

`a_borrowed_rust_value_of_unknown_size_has_no_assumed_bytes` in `tests/rust_import/generic_layouts.rs` covers a parameter, a local, a control of known size, and calls that borrow the value. No existing test was changed.

## Checks

- Gate on 8c8726b0ee: 11,125 of 11,126 pass. `rewriting_a_pointer_cell_address_names_the_complete_read` hit its 30 s limit. Alone it passes in 21–22 s here and in 25–27 s on master 86c7faf888, the master this branch includes.
- Fact-stability audit of design/charon-trial and examples, before merging current master: 0 failing, with the same counts as without this change.
- 50 byte-range and result claims compared with the previous version: 24 false claims that verified are refused, 4 true claims are lost as described above, and the other 22 are unchanged.
- Nightly `rust_import` on 7e71a409cd, which includes master 9e636dcb2b: 585 of 589 pass. `charon_generic_trait_instances_refine_their_interfaces` fails the same way on that master. The other three are the known `Stack<T>::pop` failures: `charon_generic_stack_verifies_once_for_every_type`, `charon_generic_container_verifies_through_a_dyn_container` and `charon_stack_transport_repairs_expand_and_replay`.
- Clippy on 7e71a409cd refused one line of `src/surface/tests/expansion_tests.rs`, which came from master. Before that merge it was clean. It was not run again on 8c8726b0ee.

Not run: the other nightly suites, and a speed comparison.

## Design check

- Part: memory (fast).
- Why this part: a block's size is fixed when the block is declared.
- Fast: declaring a block reads only its type. The initialization check looks up the block and the cell by address and compares at most eight bytes. Nothing is scanned, so no scaling test was added.
- Slow: not touched.
- Fact-stable: reads no facts.
- Failure: the existing "no checked source proof was constructed for `viewable(...)`".

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
