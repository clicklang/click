# For your decision: row 372, freed pointers read again from memory

**What it closes.** `free(p)` leaves `a[i]`, a global or a struct field still
holding the freed pointer. Click accepts using it when it is read again after
the free, and can then prove results that gcc doesn't give.

**Why it needs your yes.** It adds 167 source lines, and it makes some
proofs cost more.

**Cost**, in Click's work units, for repeated reads of `a[i]` after a free:

| | without it | with it | |
|---|---|---|---|
| a call between reads, 64 rounds | 338,051 | 377,239 | +12% |
| a store between reads, 64 rounds | 69,733 | 111,683 | +60% |

These are the worst shapes found, within 2 points. The cost grows in proportion to the number of
reads. cJSON: 33 of 33 proofs pass, with 102 more units in 168.9 million. No
project we measured (rbtree, Bitcoin, json-c) moves by 1%.

**Correct programs lost:** none known.

**Still accepted after it:**
- `a[i]` read after a store into the same array, such as `a[0] = r`;
- a read more than 4 frees, calls or stores after the block was freed or the
  cell last read;
- an owned cell read after a loop that neither declares its resources nor
  states the cell's value;
- a local that a loop leaves holding a freed pointer (row 377).
