# Owe a byte of 0 or 1 at each `_Bool` read

A C program can put any byte into a `_Bool` object with `memcpy`, a struct
copy or a write through `unsigned char *`. Reading that object as a `_Bool`
is undefined unless the byte is 0 or 1 (C23 6.2.6.1p5). Click assumed the
read always gave 0 or 1, so it proved false claims. It verified this `f`,
which returns 0 when compiled with GCC at `-O0`:

```c
struct s { int a; _Bool b; };
int get(struct s *v) { return v->b; }
int f(void) {                       /* ensures result == 1 */
    unsigned char x[8] = {2, 2, 2, 2, 2, 2, 2, 2};
    struct s v;
    memcpy(&v, x, 8);
    int r = get(&v);
    return r == 0 || r == 1;
}
```

## The rule

- A C read of a `_Bool` owes that its byte is at most 1, unless a `_Bool`
  store in the same function wrote it. Facts only discharge the obligation;
  they never change the value read.
- `owns` and `views` clauses over a whole struct object, a `_Bool` field or a
  `_Bool` global carry that fact for each `_Bool` member, also in `loop`
  blocks. A caller proves it and a callee may use it. Arrays of `_Bool`
  carry none; state their bytes explicitly.
- Copying a struct owes nothing, as in C. The copy keeps the byte, and the
  later read owes it.

## What existing proofs may need

- `views flag;`, or a clause for the bytes, where a function reads a flag it
  did not write. Two mdtests needed this:
  `a_bool_cell_read_is_its_byte_tested_against_zero.md` (one function) and
  `a_bool_global_reads_as_its_byte_in_annotations.md` (three functions).
  Of 52 true test programs that master proves, 7 need one added line.
- `owns uninitialized(*v)` instead of `owns *v`, where a function copies
  arbitrary bytes over a struct: it cannot promise a valid flag on return.
- A short proof where a flag's byte arrives by `memcpy`. Through a
  user-written copy wrapper, the wrapper must also promise `bytes::equal`.

Before, this needed no proof block:

```click
void fill(struct s* v, const uint8* x) {
    owns *v;
    views x[0..8];
    requires x[4] <= 1u8;
    ensures 0 == 0;
}
```

After, it needs:

```click
} by {
    step();
    have (0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }) by {
        close();
    }
    instantiate((0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }), 4u64);
    step_until(function.exit);
    close();
}
```

## Cost

One fact per `_Bool` member per contract, so the time grows linearly with the
number of flags. Whole `click verify` run on a release build, median of 5:

| `_Bool` members | one function, before | after | with a caller that proves them, before | after |
|---|---|---|---|---|
| 1 | 0.14 s | 0.14 s | 0.15 s | 0.16 s |
| 8 | 0.12 s | 0.16 s | 0.15 s | 0.21 s |
| 32 | 0.15 s | 0.20 s | 0.15 s | 0.39 s |
| 128 | 0.14 s | 0.43 s | 0.17 s | 1.08 s |

A scaling test covers several sizes.

## Testing

On this commit, based on master d144cd4a:

- `scripts/check.sh`: 11,013 + 5 tests passed.
- Clippy on all targets with `-D warnings`: clean apart from one
  `needless_borrows_for_generic_args` error in
  `tests/rust_import/generic_traits.rs`, which d144cd4a already has.
- All 2,324 scaling tests passed.
- 220 nightly tests matching bool, flag, byte, memcpy, representation,
  Bitcoin, rbtree and json-c passed. The full nightly suite was not run.
- Fact-stability audit over `mdtests`: 0 failing.
- 88 false programs are refused. New mdtests cover `memcpy` into a struct that
  a callee reads, a struct copy, a byte write and a representation copy.

The same change on the earlier master 33c94d1a passed cJSON and all eight
json-c projects with no proof edits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
