# Two `break`s under `if`s that write a cell owe the invariant about it

One `break` writes `*p`, one leaves it alone, and the false guard leaves it alone.
The write is not lost because the other two exits agree.

```c filename=two_breaks_that_write_a_cell_owe_the_invariant_about_it.c
void f(int *p, int n) {
    while (n > 0) {
        if (n == 3) {
            *p = -1;
            break;
        }
        if (n == 2) {
            break;
        }
        n = n - 1;
    }
}
```

```click
verifying "two_breaks_that_write_a_cell_owe_the_invariant_about_it.c";

void f(int32* p, int32 n) {
    requires n >= 0;
    owns *p;
    ensures *p == old(*p);
} by {
    loop {
        decreases n;
        invariant n >= 0;
        invariant *p == old(*p);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
