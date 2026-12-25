# Lane 9 working notes (not part of any patch)

Paused 2026-12-25 17:40 UTC at the coordinator's request.

## Rows 326/330/332: `claude/soundness-09-whole-block-bounds`, 31287b77bd

7725b2bd0b (source, gate exit 0) and 31287b77bd (docs only, docs check exit 0).
Draft PR text: `pr-326-330-332.md`.

Do before this goes to the user:

1. **Index types other than `int` lose true programs** (found by lane 3,
   first program confirmed here). Accepted on 6908dc0935, refused on 7725b2bd0b:
   `int f(int *y, unsigned long i) { unsigned char *p = (unsigned char *)(void *)y + i; return 0; }`
   with `views y[0..4]; requires i <= 16;`. Lane 3 reports the same for
   `long` and `unsigned int`, and with `views y[0..n]`. `byte_range_bounds` is
   the place to look; it was only tried with an `int` index.
2. Lane 3's other lost shapes, no repair found: a range `y[n..n+2]` with
   `n * 4 <= i and i <= n * 4 + 8`; a claim at `i` used for a step at `j <= i`.
   Lane 3 tried no repair for `requires not defined(...)` giving bounds of `i`.
   Five more programs are repaired by one to three `have` lines.
3. The raise-lower audit reports 216 failures on 7725b2bd0b (36 unraised, 51
   unlowered, 129 differs). The newest earlier log here has 209 (29, 51, 129).
   The 7 more unraised facts are not explained: the audit of 6908dc0935 was
   stopped before it ran. Fact-stability: 1 failure, as in earlier logs.
4. Results asked for and not received: lane 1 (cJSON), lane 19 (json-c,
   Bitcoin, rbtree), lane 6, and lane 3's older sets. Loops are untested.

Lane 3 found no false program accepted: 55 that the base accepts are refused.

## Row 364, `p->z + i` after `malloc(n)`: the last commit on this branch

`address_base_bounds` states no bound when neither offset nor size is spelled
in whole elements (`None => Vec::new()`). The experiment uses
`byte_block_bounds` there for every pointer, not only byte views. It makes the
parameter `whole` of that function unused, so it can be removed.

Measured with a debug build on 16 tables, against 7725b2bd0b:

- Closed: all 6 `p->z + i` programs, and all 4 `p[n].a + k` programs.
- Lost, true: 10 in `heap-array-programs.txt` (`ci_*_ok` and `mi_*_ok` for
  `ak mk tk wk zk`: `p[i].a + k` with `i < n` and `k < 6`, `int` count, from
  `calloc` and `malloc`), and `p_zk` (`p[i].z + k` in `malloc(n)` with
  `i * 32 + 32 <= n`).
- The two of these looked at fail with an internal error: "Click could not
  raise the generated statement safety obligation". The bound of two scaled
  indices is an exact sum with no Surface form.

So it is not usable as it is. Next idea, not tried: for an element of a struct
array plus an offset inside the element, bound the element index by the count
and leave the inner offset to the member's bounds. Keep the exact bytes for one
index, which closes `p->z + i` with no loss seen here.

Not run on the experiment: gate, mdtests, examples, audits.
