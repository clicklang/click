Title: Count the vectors a dropped Rust struct owns

```text
Design check
- Part: the sidecar's type resource writer (`rust_type_resources.rs`) and
  default clauses (`rust_reference_authority.rs`), and the Rust import (fast)
- Why this part: they already say what each Rust type owns, and said a
  plain struct owns nothing
- Fast: a struct's layout by its name, then that struct's own fields.
  `a_struct_that_owns_a_vector_costs_its_own_fields_at_each_use` runs 16 to
  128 uses (linear) and 0 to 1,024 unrelated structs (constant work)
- Slow: not touched
- Fact-stable: the writer runs on the sidecar's tokens before any proof and
  reads no facts; the fact-stability audit was not run
- Failure: `missing resource fact` naming the vector, or at capture
  "destructor of a struct holding a vector"
```

Dropping a struct frees the vectors in its fields. Click counted a plain struct
as owning nothing, so a function could free a vector and still promise it back:

```rust
pub struct Log { entries: Vec<u32> }
pub fn wrapped(v: Vec<u32>) { let log = Log { entries: v }; }
```

`fn logs::wrapped(v: Vec<u32>) { owns Vec<u32>(v); }` verified. The same went for
by-value parameters, reassignment, a drop on one branch, `Box<Log>`, a generic
callee that drops its `T`, and `Option`, `Result` and nested vector fields. We
found no wrong value from it: supported Rust cannot compare the addresses.

A struct now owns what its vector fields own, as a generic struct already did:
`logs::Log(log)` is `Vec<u32>(log.entries)`. Its drop consumes that, a by-value
parameter consumes it by default, and a result produces it.

Two correct programs newly verify: moving one vector out of a struct of two, and
destructuring a struct (`left` and `opened` in the new fixture).

## What stops verifying

1. A struct with an `Option<Vec<T>>` or `Result` field, built and dropped in one
   function, needs a `fold`. For
   `let slot = Slot { entries: Some(v) };`:

   ```
   // before
   fn m::optional(v: Vec<u32>) { consumes Vec<u32>(v); }
   // after
   fn m::optional(v: Vec<u32>) { consumes Vec<u32>(v); } by {
       fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v)));
   }
   ```

   Generic structs already need this. It works for `Some`, `Ok` and `Err`.

2. A struct with a vector field and its own `Drop` is refused at capture, with no
   workaround. A struct with a box field and its own `Drop` already is.

   ```rust
   // before: captured. after: "destructor of a struct holding a vector"
   pub struct Log { entries: Vec<u32> }
   impl Drop for Log { fn drop(&mut self) {} }
   ```

No checked-in example or project builds or drops such a struct.

## Tests

`tests/rust_import/struct_vectors.rs` and `design/charon-trial/struct-vectors`:
12 proofs, nine false claims refused, a single-file unit, the destructor refusal,
and expansion replay (nightly).

Run:
- `scripts/check.sh`: passed, 11,124 tests. The scaling test and a sentence in
  `docs/reference/rust.md` came after it; the four `rust_type_resources` tests
  and `scripts/check.sh --docs-only` passed with them.
- 19 `rust_import` tests on vectors, owned generics and options, drops and value
  sizes, nightly ones included: passed.
- The default `rust_import` suite: 90 of 92 passed and 2 hit the 30-second limit;
  both passed with the longer limit. This was before a small correction for
  single-file units.
- `cargo clippy --all-targets -- -D warnings`: fails on four errors in
  `tests/rust_import/generic_layouts.rs`, which this change does not touch.

Not run: the rest of the nightly suite, and the expansion, raise-lower and
fact-stability audits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LUVYXGR4ZaPaqJwbP
