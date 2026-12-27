# A call may not write and read one cell of a closed resource

`both` takes the cell to write and lends it to read. Opening `buf(p)` for the
read does not supply the cell twice: if it did, the contract would say that
the cell both changed and did not.

```c filename=a_call_may_not_write_and_read_one_cell_of_a_closed_resource.c
int both(int *p, const int *q);
int twice(int *p) { *p = 1; return both(p, p); }
```

```click
verifying "a_call_may_not_write_and_read_one_cell_of_a_closed_resource.c";
resource buf(p: int32*) { owns p[0..2]; }
extern int32 both(int32* p, const int32* q) {
    owns p[0..1];
    views q[0..1];
    ensures q[0] == old(q[0]);
    ensures p[0] == 7;
}
int32 twice(int32* p) {
    owns buf(p);
    ensures 1 == 0;
} by {
    with (buf(p)) { step(); }
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: overlaps a live borrow
```
