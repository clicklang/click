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
  `_Bool` global, or over `*b` for a Rust `bool` reference `b`, carry that fact
  for each `_Bool` member, also in `loop` blocks. A caller proves it and a
  callee may use it. Arrays of `_Bool` carry none; state their bytes
  explicitly.
- Copying a struct owes nothing, as in C. The copy keeps the byte, and the
  later read owes it.

## Bytes of a global that is not `static`

A caller must now prove a bound on the byte of a `_Bool` global it returns.
Click found that proof and then dropped it, because it could not write
`(&g as (uint8 *))[0] <= 1u8` back in source form for a global that is not
`static`. One line in `surface_synthesis.rs` names the address from the
global's own slot. Byte bounds on such `int` and `long` globals, which failed
before this change, prove as well.

## Compatibility

Some existing proofs will be refused until they are changed:

- **A C function or loop that reads a flag it did not write:** add
  `views flag;`, `views *p;`, or a clause for the byte. Two mdtests needed
  this: `a_bool_cell_read_is_its_byte_tested_against_zero.md` (one function)
  and `a_bool_global_reads_as_its_byte_in_annotations.md` (three functions).
- **A function that copies arbitrary bytes over a struct:** write
  `owns uninitialized(*v);` instead of `owns *v;`. It cannot promise a valid
  flag on return.
- **A Rust loop that reads and writes `*b` through `b: &mut bool`:** add
  `owns *b;` to its `loop` block. Other Rust functions need no change: the
  clause Click derives from `&bool` or `&mut bool` carries the fact.
- **A flag whose byte arrives by `memcpy`:** add a short proof. Through a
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
number of flags. Whole `click verify` run on a release
build, median of 5, measured on master d144cd4a:

| `_Bool` members | one function, before | after | with a caller that proves them, before | after |
|---|---|---|---|---|
| 1 | 0.14 s | 0.14 s | 0.15 s | 0.16 s |
| 8 | 0.12 s | 0.16 s | 0.15 s | 0.21 s |
| 32 | 0.15 s | 0.20 s | 0.15 s | 0.39 s |
| 128 | 0.14 s | 0.43 s | 0.17 s | 1.08 s |

A scaling test covers several sizes.

## Testing

On this commit, based on master 23ad8152:

- `scripts/check.sh`: 11,072 + 5 tests passed.
- Clippy on all targets with `-D warnings`: clean.
- All 2,345 scaling tests passed.
- Fact-stability audit over `mdtests`: one failing line, in
  `unfolding_a_struct_does_not_write_bytes_inside_an_eight_byte_field.md`.
  Plain master reports the same one; it came with #7902.
- 88 false C programs that master accepts are refused. New mdtests cover
  `memcpy` into a struct that a callee reads, a struct copy, a byte write and
  a representation copy. A new Rust test covers `&bool` and `&mut bool`, with
  written and derived clauses, through calls.

On earlier versions of this change:

- 88 nightly Rust tests matching bool, flag, reference, borrow and loop passed
  on master 56e7021f.
- 220 nightly tests matching bool, flag, byte, memcpy, representation,
  Bitcoin, rbtree and json-c passed on master d144cd4a, before the Rust
  reference clauses were added. The full nightly suite was not run.
- linux-rbtree, Bitcoin and json-c passed with no proof edits and no slowdown,
  also before the Rust clauses. cJSON passed on master 33c94d1a.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
