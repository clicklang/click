# Row 414: a copy made before the arms meet, a free after it (design, no code yet)

**Replaced by `freed-pointer-design.md`, which covers this row with six others.**

**The gap.** All of these are accepted today, on master and with row 412:

```c
int *v = 0; if (k) { v = p; }          free(p); return v == 0;     /* local */
if (k) { *a = p; }                     free(p); return *a == 0;    /* memory cell */
while (k > 0) { v = p; k = 0; }        free(p); return v == 0;     /* loop */
```

Where paths meet, `v` becomes a new unknown value. Nothing records that it may be `p`, so `free(p)` leaves it usable.

**One rule for all forms.** Where paths meet, note for each pointer that a path held who may hold it now. When a
block is freed, mark every noted holder, as row 412 marks every pointer known to equal the block.

- The note is an index: pointer → holders. A holder is a merged local or a memory cell.
- **Branches, `switch`, `try`:** the join already visits the locals that differ between the arms, and the cells an
  arm changed. Those are the only ones that get notes.
- **Free:** row 412's visit of equal pointers also follows the notes. A local gets a mark. A cell is added to the
  cells that joins are asked about; the answer a join kept for it is dropped, and what an arm left in the cell is
  also checked against what is freed by now.
- **Loops:** the head's unknown local may be the value on the way in or the one a pass ends with. A pass's value is
  noted if its name means something outside the pass, such as `p`. If a pass frees such a pointer while the local may
  still hold it from an earlier pass, the existing check "the next pass may read the local" must refuse it. This is
  settled once every pass is checked, as row 377's marks are.

**Cost.** A join pays for the locals and cells its arms changed. A free pays for the holders of its own block, each
marked once. No step looks at all locals, cells or notes.

**Size, estimated:** 60 lines for locals at branches, 60 for cells at branches, 90 for locals at loops: about 210.

**Correct programs it would refuse.** `if (k) { v = p; } else { v = w; } free(p); if (!k) { use(v); }`, when the proof
rejoins the arms of the first `if`. Splitting on `k` still verifies it. How many real programs do this isn't measured.

**Left out:** a memory cell that a loop writes. That is row 377's stated limit and overlaps with row 388.
