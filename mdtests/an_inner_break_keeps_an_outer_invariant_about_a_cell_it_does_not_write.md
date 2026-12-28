# An inner `break` keeps an outer invariant about a cell it does not write

The inner `break` writes `*q`. Both loops keep the invariant about `*p`, which
the inner loop reads at its own head, so the outer back edge has it as well.

```c filename=an_inner_break_keeps_an_outer_invariant_about_a_cell_it_does_not_write.c
int f(int *p, int *q, int n, int c) {
    int i = 0;
    while (i < n) {
        while (c) {
            *q = -1;
            break;
        }
        i = i + 1;
    }
    return *p;
}
```

```click
verifying "an_inner_break_keeps_an_outer_invariant_about_a_cell_it_does_not_write.c";

int32 f(int32* p, int32* q, int32 n, int32 c) {
    requires 0 <= n;
    owns *p;
    owns *q;
    ensures result == old(*p);
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant *p == old(*p);
        invariant 0 <= i and i <= n;
        maintain by {
            step_until(loop(1).entry);
            loop {
                decreases 1;
                invariant *p == old(*p);
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
