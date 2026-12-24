**Title:** Refuse a Rust type parameter that may be unsized

Click gave every box of a type parameter eight bytes. When the parameter is declared `T: ?Sized` the box can be 16 bytes, because it also holds a length or a vtable. So Click verified this claim, which is false at `T = [u32]`, where the store lands at byte 16:

```rust
#[repr(C)]
pub struct Pair<T: ?Sized> { pub first: Box<T>, pub second: u64 }
pub fn set<T: ?Sized>(p: &mut Pair<T>) { p.second = 1; }
```
```
fn borrow::set<T>(p: &mut borrow::Pair<T>) {
    owns *p;
    ensures (p as (uint64 *))[1] == 1u64;
}
```

Such a type parameter is now refused at import: "Rust frontend does not support type parameter that may be unsized (`?Sized`)".

## What no longer imports

- A generic struct with a `T: ?Sized` parameter.
- A function with a `T: ?Sized` parameter, unless a crate trait bounds `T`.

This includes programs that hold no box of `T`, such as `fn f<T: ?Sized>(p: &T) -> &T`, so some correct programs are refused. The remedy is to remove `?Sized`, if the program does not use the function or struct at an unsized type.

A function's parameter bounded by a crate trait, and a trait's own `Self`, still import. Boxes of those were already refused.

`RESOURCE_SEMANTICS_VERSION` does not change. `click verify` imports the capture on every run, so a project that verified before is refused too, also with `--locked`. No capture changes.

## Tests

`rust_import_refuses_a_type_parameter_that_may_be_unsized` checks that three `?Sized` programs are refused, and that the claim above still verifies when `T` is sized. No existing test changes.

## Checks

On 7b09d3a225, which includes master 110ffca768:
- Full gate: 11,014 of 11,014 pass.
- `cargo clippy --all-targets -- -D warnings`, with `clippy::needless_borrows_for_generic_args` allowed, and `cargo fmt --check`: clean.
- Nightly `rust_import`: 550 of 567 pass. The other 17 also fail on master 110ffca768 without this change.

The head, cdf6055955, then merged master 35cd6f6597 without conflicts; these checks were not run again on it.

On an earlier head, before either merge with master, all 425 runs over the Rust sidecars in `design/` had the same exit status as on master.

Not run: the C++, compiler-import and mdtest nightly suites, and the audits.

## Design check

- Part: Rust import (fast).
- Why this part: the import decides the size of a box.
- Fast: reads only the declaration's own trait bounds, once for each import of a generic item. No scaling test was added.
- Slow: no search.
- Fact-stable: reads no facts.
- Failure: the message above.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
