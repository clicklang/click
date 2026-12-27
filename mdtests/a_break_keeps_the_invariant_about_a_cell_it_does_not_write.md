# A `break` keeps the invariant about a cell it does not write

The `break` writes `p[i]`, which is inside the array only where `i < n` holds.
That is a fact of the `break` and not of the false guard, and the exit that wrote
the element is the one that separates it from `*q`.

```c filename=a_break_keeps_the_invariant_about_a_cell_it_does_not_write.c
void f(int *p, int *q, int n) {
    int i = 0;
    while (i < n) {
        if (i == 7) {
            p[i] = 1;
            break;
        }
        i = i + 1;
    }
}
```

```click
verifying "a_break_keeps_the_invariant_about_a_cell_it_does_not_write.c";

void f(int32* p, int32* q, int32 n) {
    requires 0 <= n;
    owns p[0..n];
    owns *q;
    ensures *q == old(*q);
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i;
        invariant i <= n;
        invariant *q == old(*q);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
