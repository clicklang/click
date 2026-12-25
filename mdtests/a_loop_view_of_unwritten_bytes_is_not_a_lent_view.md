# A loop view of unwritten bytes is not a lent view

The loop's view is of the function's own unwritten `p`, under the name `q`. The
view the caller lent is of other bytes.

```c filename=a_loop_view_of_unwritten_bytes_is_not_a_lent_view.c
int f(unsigned char *p, unsigned char *z, unsigned char *q) {
    int i = 0;
    int s = 0;
    while (i < 2) {
        s = q[1];
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "a_loop_view_of_unwritten_bytes_is_not_a_lent_view.c";

int32 f(uint8* p, uint8* z, uint8* q) {
    owns uninitialized(p[0..4]);
    views z[0..4];
    requires q == p;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        views q[1..2];
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
