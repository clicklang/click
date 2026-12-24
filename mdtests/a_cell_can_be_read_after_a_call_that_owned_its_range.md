# A cell can be read after a call that owned its range

A call answers for a run of at most 64 elements slot by slot and for a longer
one at once. Only the first way records that the forgotten cells are still
initialized. Both let the caller read a cell the callee may have written, also
after an uninitialized block has appeared, and both keep the cell just past the
range.

```c filename=a_cell_can_be_read_after_a_call_that_owned_its_range.c
void fill64(int32 *p) { p[0] = 9; }
void fill65(int32 *p) { p[0] = 9; }

int32 short_run(int32 *p) {
    int32 *q;
    int32 r;
    p[63] = 5;
    fill64(p);
    q = malloc(4);
    if (q == 0) { return 5; }
    r = p[2];
    free(q);
    return p[63];
}

int32 long_run(int32 *p) {
    int32 *q;
    int32 r;
    p[64] = 5;
    fill65(p);
    q = malloc(4);
    if (q == 0) { return 5; }
    r = p[2];
    free(q);
    return p[64];
}
```

```click
verifying "a_cell_can_be_read_after_a_call_that_owned_its_range.c";

void fill64(int32 *p) { owns p[0..63]; }
void fill65(int32 *p) { owns p[0..64]; }

int32 short_run(int32 *p) {
    owns p[0..64];
    ensures result == 5;
}

int32 long_run(int32 *p) {
    owns p[0..65];
    ensures result == 5;
}
```

```expect
pass
```
