Row 388: loops that leave a freed pointer in a memory cell.

- `cells.py`, `undecided_store.py` and `freed_by_inner_loop.py` write one folder per program and `truth` (name, 1 = correct, cell, how it is freed, how it is used).
- `run.sh BIN` verifies them, `tab.py BIN` counts.
- `param_cell_...`, `address_taken_...` and the two `undecided_store_...` pairs are wrong programs that b786ecad24 and d5316f45ba both accept.
- The two `correct_...` pairs are correct programs that d5316f45ba accepts and b57ba92e7a refuses.
