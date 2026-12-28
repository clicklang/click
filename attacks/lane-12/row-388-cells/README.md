Row 388: loops that leave a freed pointer in a memory cell.

- `cells.py`, `undecided_store.py` and `freed_by_inner_loop.py` write one folder per program and `truth` (name, 1 = correct, cell, how it is freed, how it is used).
- `run.sh BIN` verifies them, `tab.py BIN` counts.
- `param_cell_...`, `address_taken_...` and the two `undecided_store_...` pairs are wrong programs that b786ecad24 and d5316f45ba both accept.
- The two `correct_...` pairs are correct programs that d5316f45ba accepts and b57ba92e7a refuses.

## dd7933dc47, and with 8932ddf32b merged

- Main set: the same 50 of 1,260 wrong programs verify on both. On dd7933dc47,
  3,071 of 3,258 correct ones verify; plain master 1e27905746 also verifies the
  80 `a[1 - k]` reads.
- `split.py` adds a split on `k == 0`. With 8932ddf32b merged, those 80 verify
  and the 140 wrong programs with the same cell are refused.
- `after-literal-offsets/`: two wrong programs with no loop that 8932ddf32b
  lets through, by removing an unrelated refusal. The store `a[1] = 0` with
  `k == 0` stated drops the mark on `a[k]`, which is row 413.
