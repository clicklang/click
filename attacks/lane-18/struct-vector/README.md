# Row 356: dropping a struct that holds a `Vec`

On master 7cd2653e01 a plain Rust struct with a `Vec` field counts as owning
nothing, so its drop frees the vector and Click keeps the vector's resource:

```rust
pub struct W { v: Vec<u32> }
pub fn g(v: Vec<u32>) { let w = W { v }; }
```

`fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }` verifies, though
`g` freed `v`. No wrong value was found: supported Rust has no raw pointers, so
it cannot compare the addresses.

`fix.patch` (against 7cd2653e01, source, tests and docs) gives such a struct its
fields' resources. It costs two things. A struct with an `Option<Vec<T>>` or
`Result` field built and dropped in one function needs a `fold` before the drop.
Reassigning one needs a `fold` for each value.
A struct with a vector field and its own `Drop` is refused at capture.

`python3 h.py BIN` captures and verifies each program, `_F` false and `_T` true,
with the `click` binary `BIN` named in `lib.py`'s directory `S`.

- `h.py`, `k.py`: the false claims and their twins.
- `dr.py`: explicit `drop`, which the first version of the patch missed (lane 23
  found it). `reas.py`: reassignment.
- `s.py`: neighbouring types (nested vectors, tuples, arrays, `String`, `Rc`,
  enums, single-file units). `bv.py`: a struct with a box and a vector.
  `gg.py`, `gd.py`: generic drops, `Option` methods, generic `Drop`.
- `rf.py`: the `fold` for a `Result` field. `pr-text.md`: the pull request text.
- `n.py`, `o.py`, `q.py`: lengths, indexes, loops, and boxes in vectors.
- `z.py`, `q2.py`, `reuse.c`: Click proves that a new box differs from a freed
  one, which an allocator that reuses addresses makes false. Rust programs
  cannot observe it; for `reuse.c`, which can, Click refuses the false claim.
- `count/`: master, too, cannot read back eight facts about `log.entries` after a
  push into a local struct's vector (`click audit raise-lower m.click`).
