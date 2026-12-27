# For your decision: row 372, freed pointers read again from memory

**What it closes.** `free(p)` leaves `a[i]`, a global or a struct field still
holding the freed pointer. Click accepts using it when it is read again after
the free, and can then prove results that gcc doesn't give.

**Why it needs your yes.** It adds 171 source lines, and it makes some
proofs cost more.

**Cost**, in Click's work units, for repeated reads of `a[i]` after a free:

| | without it | with it | |
|---|---|---|---|
| a call between reads, 64 rounds | 359,197 | 369,565 | +3% |
| a store between reads, 64 rounds | 75,897 | 119,969 | +58% |
| 64 frees in a row, no such read | 378,707 | 378,367 | none |

The store row is the worst shape found. The added cost grows in proportion to
the number of reads. On an earlier version, cJSON passed 33 of 33 proofs with
102 more units in 168.9 million, and no project measured (rbtree, Bitcoin,
json-c) moved by 1%.

**Correct programs lost:** none known.

**Still accepted after it:**
- `a[i]` read after a store into the same array, such as `a[0] = r`;
- a read more than 4 frees, calls or stores after the block was freed or the
  cell last read;
- an owned cell read after a loop that neither declares its resources nor
  states the cell's value;
- a local that a loop leaves holding a freed pointer (row 377).
