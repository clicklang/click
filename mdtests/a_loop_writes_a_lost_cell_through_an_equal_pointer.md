# a loop writes a lost cell through an equal pointer

Each pass hands a cell of `p` back unwritten and writes it under its other name.
`p[0]` keeps its value throughout, though the loop holds only what `q` names.

```c filename=a_loop_writes_a_lost_cell_through_an_equal_pointer.c
void lose(unsigned char *x);
void fill(unsigned char *x);

int lent(unsigned char *p, unsigned char *q, int n) {
    int i = 0;
    lose(q);
    while (i < 3) {
        fill(q);
        lose(q);
        i = i + 1;
    }
    fill(q);
    return p[0] + p[1] + p[2] + p[3];
}

int stored(unsigned char *p, unsigned char *q, int n) {
    int i = 0;
    while (i < 3) {
        lose(p + 2);
        q[1] = 1;
        i = i + 1;
    }
    return p[2];
}
```

```click
verifying "a_loop_writes_a_lost_cell_through_an_equal_pointer.c";

extern void lose(uint8* x) {
    consumes x[0..1];
    produces uninitialized(x[0..1]);
}

extern void fill(uint8* x) {
    consumes uninitialized(x[0..1]);
    produces x[0..1];
}

int32 lent(uint8* p, uint8* q, int32 n) {
    requires 4 <= n;
    requires q == p + 1;
    owns p[0..n];
} by {
    step_until(loop(0).entry);
    loop {
        owns q[0..2];
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
}

int32 stored(uint8* p, uint8* q, int32 n) {
    requires 4 <= n;
    requires q == p + 1;
    owns p[0..n];
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
}
```

```expect
pass
```
