# a loop may not lose a cell written through an equal pointer

The pass writes `q[1]`, which is `p[2]`, and hands it back unwritten after.

```c filename=a_loop_may_not_lose_a_cell_written_through_an_equal_pointer.c
void lose(unsigned char *x);

void f(unsigned char *p, unsigned char *q, int n) {
    int i = 0;
    while (i < 3) {
        q[1] = 1;
        lose(p + 2);
        i = i + 1;
    }
}
```

```click
verifying "a_loop_may_not_lose_a_cell_written_through_an_equal_pointer.c";

extern void lose(uint8* x) {
    consumes x[0..1];
    produces uninitialized(x[0..1]);
}

void f(uint8* p, uint8* q, int32 n) {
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
fail: the body path does not reach the loop-head state
```
