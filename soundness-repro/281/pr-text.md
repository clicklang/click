**Title:** Give Rust library values, enums and tuples the size rustc gives them

Click treated every `Option`, `Vec`, enum or tuple held in memory as eight bytes. It verified this claim, which is false because `value` takes 16 bytes and the store writes all of them:

```rust
pub struct Held { pub value: Option<u64>, pub count: u64 }
pub fn set(held: &mut Held, value: Option<u64>) { held.value = value; }
```
```
fn set(held: &mut Held, value: Option<u64>) {
    owns *held;
    ensures (held as (uint64 *))[1] == old((held as (uint64 *))[1]);
}
```

These values now take the size and alignment rustc gives them. `click capture` runs Charon a second time with `--monomorphize` and records the size of each generic instance. One size is written into Click: `Option<Box<T>>` is eight bytes for every `T`, as `core::option` documents for a sized `T`. Without it, proofs from #7869 in generic-stack, generic-container and owned-options fail. A value with no recorded size has an unknown size, `sizeof(T)`, and Click no longer assumes eight bytes for it.

One change is a precaution. After a store of unknown size to heap or static storage, the point-read index now drops everything it recorded about the object, as it did for locals, and not only eight bytes. No program is known to reach this.

`RESOURCE_SEMANTICS_VERSION` rises to 113, so certificates made before this are stale.

## What is refused that master accepts

False claims like the one above, and some true programs. When a value's size is unknown, two kinds of true claim can fail:
- storing the value into a struct field;
- that the value itself, or `*b`, is unchanged after a store to a separate `*a`, of the same type or, in a generic function, of any type.

A contract also cannot write `memory(x)` for a variable `x` of unknown size (tested only with `Option<T>`).

A size is unknown in these cases:

| Value | Remedy |
|---|---|
| Library value or tuple in a capture made before this change | Capture again |
| `Option<T>` or `Result<T, _>` of a type parameter, in a generic function (`Option<Box<T>>` has a known size) | None: the size differs with `T`. Plain `T` has the same limit on master |
| Value over 4096 bytes | None yet |
| Zero-sized enum (second claim only; a struct with such a field is refused at import on master too) | None yet |

All 135 Rust proof files in the repository that verified before still did with their old captures (checked on an earlier head).

An older Click does not accept a new capture. It captures the source again if its Rust front end is installed, which overwrites the file with one that has no sizes, and otherwise stops and asks for the front end.

C++ template parameters are not changed by this.

## Size

Against master 898577e244:

- Source: 46 files, +825 −124 (without scaling tests: 42 files, +713 −123)
- `tests/`: 15 files, +153 −25
- Docs: 2 files, +32 −0
- Examples and fixtures: 213 files, +726 −424, mostly recaptured artifacts

## Changes to existing tests

`frozen_gate_fixtures_match_live_charon_extraction` (nightly) compares 25 saved captures with fresh ones. Fresh captures now also record sizes, so it would fail. The change:
- If the saved file has no `instance_layouts`, the test takes that entry out of the fresh capture and compares the sizes, collected over all fixtures, with values written in the test.
- It compares everything else whole, as before.

No difference is ignored: a wrong, missing or extra size fails the test. Five of the 25 saved captures were made again, and sizes are the only thing added to them; those are compared whole. The other 20 are as on master. The sizes written in the test are `(&[u8], &[u8])` 32, `(i32, bool)` 8, `(usize, bool)` 16, `Option<&u8>` 8 and `slice::Iter<u8>` 16.

Three assertions said that a library type or enum does not have an abstract size. That now depends on the capture, so they say that it is not a type parameter, which is what they were distinguishing. They are in `an_algebraic_read_is_its_load_decoded_at_its_algebraic_type`, `a_primitive_does_not_rebind_an_abstract_layout_with_the_same_spelling` and `resolving_independent_graphs_uses_the_declaration_and_arguments`. Three calls in `an_abstract_value_seeded_unchanged_is_its_source_states_load` pass the width, 8, that the function used to assume.

`matching_an_algebraic_slot_across_a_call_uses_only_its_recorded_source` (#7869) now records an eight-byte layout for its test type before it starts. Its assertions are unchanged.

## New tests

- `tests/rust_import/value_sizes.rs`: two fixtures that verify, and ten false versions of their claims that are refused.
- `src/scaling_tests/kernel/types/value_layouts.rs`: the work of a store and a read as the number of fields, the value's width (8 to 4096 bytes) and the number of recorded types grow.

## Checks

On fb785efd9b, which includes master 898577e244:
- Full gate: 10,995 of 10,997 pass. The other two pass on 4c7de62062, which adds only a test change: `matching_an_algebraic_slot_across_a_call_uses_only_its_recorded_source` needed the setup above, and `charon_core_methods_verify_against_their_library_contracts` had timed out at 30 s on a busy machine. The whole gate was not run again on 4c7de62062.
- `cargo clippy --all-targets -- -D warnings`: clean with `clippy::needless_borrows_for_generic_args` allowed, which this script always allows; an error of that kind in `execution_tests.rs` was already on master.
- Nightly `rust_import`: 560 of 568 pass; #7869 caused the other eight, and another branch fixes them. Seven failures are adler2 expansion tests; one of those expansions, run by itself, fails the same way on master ecbb36261e. The eighth, `charon_a_library_call_is_selected_as_a_diagnostic_prints_it`, looks for text that master's `holder.click` does not contain; it was not run on master.

On earlier heads:
- Audits of the two new fixtures, run before that precaution was added: expansion has no failure. Raise-lower has 10, all of kinds a baseline without this change also shows: eight from a `Vec` push through a field, `x.0 == x.0` on a tuple, and `old(*other) == old(*other)` on an enum.

Not run on this head: the C++, compiler-import and mdtest nightly suites, and the audits of existing projects. On an earlier head, before the values over 64 bytes were added, the suites had no new failure except the frozen-fixture test that this changes, and the audits matched the baseline on 15 projects.

The precaution leaves the work counts of 10 projects the same (at most 4 units more). Speed against master f0e9bf2edb, measured before the values over 64 bytes were added: 8 projects, 7 pairs each. Median change is about -1% to +1% with old captures, except `vec-values` at +4% (9 ms), and within 3% with new ones. Instructions change by -0.1% to +0.4%.

## Design check

- Part: import, lowering and the kernel's memory indexes (fast).
- Why this part: every load and store needs its value's width.
- Fast: a layout is one hash lookup by type. The record of written bytes is the only index that works per byte; it stops at 64 bytes and answers nothing about a wider access. Scaling tests as above.
- Slow: no new search.
- Fact-stable: sizes come from the capture, not from facts.
- Failure: a missing resource names `sizeof(T)`; an unproved claim fails as any other.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
