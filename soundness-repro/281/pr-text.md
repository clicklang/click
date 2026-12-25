**Title:** Give Rust values and generic structs the sizes and offsets rustc gives them

Click treated every `Option`, `Vec`, enum or tuple held in memory as eight bytes, and laid out generic structs in declaration order. It verified both of these claims, and both are false:

```rust
pub struct Held { pub value: Option<u64>, pub count: u64 }
pub fn set(held: &mut Held, value: Option<u64>) { held.value = value; }

pub struct Packed<T> { pub first: u8, pub held: Box<T>, pub last: u8 }
pub fn mark(p: &mut Packed<u32>) { p.last = 1; }
```
```
fn set(held: &mut Held, value: Option<u64>) {
    owns *held;
    ensures (held as (uint64 *))[1] == old((held as (uint64 *))[1]);
}
fn mark(p: &mut Packed<u32>) {
    owns *p;
    ensures (p as (uint8 *))[16] == 1u8;
}
```

`value` takes 16 bytes, so the store in `set` writes word 1. rustc puts `last` at byte 9 of 16, so byte 16 is past the end of `Packed<u32>`.

`click capture` now runs Charon a second time with `--monomorphize`. It records the size and alignment of each generic instance, and the field offsets of each instance of the crate's own generic structs. Where rustc states no number, the size or offset is an unknown term, `sizeof(T)` or `offsetof`, and Click no longer assumes one.

Two sizes are fixed for every `T`, with the standard allocator only:
- `Option<Box<T>>` is one pointer, as `core::option` documents for a sized `T`.
- `Vec<T>` is three pointers. `alloc::vec` documents that it "is and always will be a (pointer, capacity, length) triplet".

Without them the generic proofs in generic-stack, generic-container, owned-options and owned-vectors fail. The pointer size comes from the capture's target. `Vec` and the allocator are recognized by rustc's own markers. A `Vec<T, &'static System>`, which is 32 bytes, keeps an unknown size.

## Two other kernel changes

- `views *x; views R(*x);` was refused when the size of `*x` is unknown; on master that happens for a plain `T`. A read may now use the view held at that address if it covers the whole value. Writes still need ownership.
- After a store of unknown size to heap or static storage, the point-read index drops everything it recorded about the object, as it did for locals. This is a precaution: no program is known to reach it.

## Imported contracts

A sidecar can import a contract proved about another Rust program. The import check compared declarations but not layouts, so a contract proved for a two-byte `K` was accepted in a program where `#[repr(u32)]` makes `K` eight bytes. The check now also compares the size and alignment of each value type that both programs name, and the field offsets of generic structs. A mismatch is refused with "the two sidecars' sources declare `K` differently".

## What stops verifying

False claims like those above, and some true ones:

| Case | Remedy |
|---|---|
| Generic struct at concrete types, in a capture made before this change: "this capture has no field offsets for `Node<u32>`: it was made before Click recorded them. Capture the source again with `click capture`" | `click verify` captures again by itself, except with `--locked` or in a Cargo unit; there, run `click capture` |
| Library value or tuple in an old capture: its size is unknown | Capture again |
| `Option<T>` or `Result<T, _>` of a type parameter, in a generic function: its size is unknown | None: the size differs with `T` |
| Generic struct with `#[repr(packed)]`: refused at import | None. Master's offsets for it were wrong |
| Import between two Rust programs that give a shared type different sizes or offsets | None: the contract may be false there |
| Value over 4096 bytes: its size is unknown | None yet |
| Zero-sized enum: its size is unknown | None yet |

When a size is unknown, these true claims can fail:
- a store of the value into a struct field;
- that the value itself, or `*b`, is unchanged after a store to a separate `*a`;
- a contract that writes `memory(x)` for a variable `x` of that type, or repeats `views *x`.

An older Click does not accept a new capture. It captures the source again if its Rust front end is installed, and otherwise stops and asks for the front end.

## Known gap, not fixed here

A borrowed local or parameter of unknown size still gets an eight-byte storage block. With `requires sizeof(Option<T>) == 2;` a proof can show `viewable((p as (uint8 *))[2..3])`, which is outside the value. Master accepts this too. No false contract is known to follow from it. It will be fixed separately.

## Captures made again

113 saved captures were made again, and the two new examples add one each. Comparing the parsed JSON of each old and new capture shows only added size and offset entries. No existing Rust source or proof was edited.

## Size

Source without scaling tests: 45 files, +969 −174. Scaling tests: +111 −1. Other tests: +505 −1. Docs: +41 −4.

## Changes to existing tests

- `frozen_gate_fixtures_match_live_charon_extraction` compares saved captures with fresh ones, and fresh ones now record sizes. If a saved file has none, the test takes the sizes out of the fresh capture and compares them with values written in the test. Everything else is compared whole, as before.
- Three assertions said that a library type or enum does not have an abstract size. That now depends on the capture, so they say that it is not a type parameter, which is what they were distinguishing. They are in `an_algebraic_read_is_its_load_decoded_at_its_algebraic_type`, `a_primitive_does_not_rebind_an_abstract_layout_with_the_same_spelling` and `resolving_independent_graphs_uses_the_declaration_and_arguments`.
- Three calls in `an_abstract_value_seeded_unchanged_is_its_source_states_load` pass the width, 8, that the function used to assume.
- `matching_an_algebraic_slot_across_a_call_uses_only_its_recorded_source` records an eight-byte layout for its test type first. Its assertions are unchanged.

## New tests

- `tests/rust_import/value_sizes.rs`: two fixtures that verify, and false versions of their claims that are refused.
- `tests/rust_import/generic_layouts.rs`: generic struct offsets, the view read, `Vec` with another allocator, an old capture, a borrowed parameter of unknown size, and the two import mismatches (an enum, and a generic struct also behind a box in another struct).
- Scaling: a store and a read as field count, value width (8 to 4096 bytes) and number of recorded types grow; and finding an instance's layout as the capture grows.

## Checks

On d3f59feb20, which includes master 2af8df7833:

- Gate: 11,093 of 11,093 pass. Clippy: clean.
- Nightly `rust_import`: 573 of 587 pass, and 14 fail.
  - Three fail because `Stack<T>::pop` in generic-stack and generic-container no longer verifies: `charon_generic_stack_verifies_once_for_every_type`, `charon_generic_container_verifies_through_a_dyn_container` and `charon_stack_transport_repairs_expand_and_replay`. A release build of master 2af8df7833 fails both proofs the same way. The three tests passed on this branch before it merged that master.
  - The other 11, eight `adler2_helpers` and three `rust_slice_*` tests, already failed on earlier master heads; they were not run on 2af8df7833.
- Fact-stability audit of design/charon-trial and examples, against master 2af8df7833: 0 failing on both. The refused count is unchanged at 4, and the same six proof containers do not verify on either.
- 44 generic struct layouts were compared with rustc's own `offset_of!`. No false offset verified; Click refuses to import 24 of the 44.

Not run on this head: the C++, compiler-import and mdtest nightly suites, the expansion and raise-lower audits, and a speed comparison. On an earlier head, without the generic-struct part, the suites had no new failure apart from the frozen-capture test above, and the median time of 8 projects changed by −1% to +1% with old captures, with one at +4% (9 ms), and by at most 3% with new ones.

`RESOURCE_SEMANTICS_VERSION` is a placeholder, 130, to be set when this is merged.

## Design check

- Part: import, lowering and the kernel's memory indexes (fast).
- Why this part: every load and store needs its value's width, and every field access its offset.
- Fast: a layout is one hash lookup by type. The record of written bytes is the only index that works per byte; it stops at 64 bytes and answers nothing about a wider access. The import check is linear in the types the imported program holds. Scaling tests as above.
- Slow: no new search.
- Fact-stable: sizes and offsets come from the capture, not from facts.
- Failure: a missing resource names `sizeof(T)`; an unproved claim fails as any other.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
