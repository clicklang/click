# A `break` that keeps the invariant about a cell it writes

The `break` leaves with `*p == n`, and `n` is positive there. Each exit
establishes `0 <= *p` about its own value, so the loop keeps the invariant with
no `have` before the `break`.

`a_break_that_writes_a_negative_value_does_not_keep_a_bound.md` is the false
counterpart.

```c filename=a_break_that_keeps_the_invariant_about_a_cell_it_writes.c
void f(int *p, int n) {
    while (n > 0) {
        *p = n;
        if (n == 3) {
            break;
        }
        n = n - 1;
    }
}
```

```click
verifying "a_break_that_keeps_the_invariant_about_a_cell_it_writes.c";

void f(int32* p, int32 n) {
    requires n >= 0;
    requires 0 <= *p;
    owns *p;
    ensures 0 <= *p;
} by {
    loop {
        decreases n;
        invariant n >= 0;
        invariant 0 <= *p;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
