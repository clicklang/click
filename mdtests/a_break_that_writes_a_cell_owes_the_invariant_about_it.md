# A `break` that writes a cell owes the invariant about it

The loop leaves at its false guard with `*p` unchanged, and at its `break` with
`*p == -1`. The invariant holds where the guard is false, but the `break` does not
establish it, so `f` cannot claim `*p` is unchanged: `g` returns -1.

`a_break_that_keeps_the_invariant_about_a_cell_it_writes.md` is the true control.

```c filename=a_break_that_writes_a_cell_owes_the_invariant_about_it.c
void f(int *p, int n) {
    while (n) {
        *p = -1;
        break;
    }
}

int g(void) {
    int a = 5;
    f(&a, 1);
    return a;
}
```

```click
verifying "a_break_that_writes_a_cell_owes_the_invariant_about_it.c";

void f(int32* p, int32 n) {
    owns *p;
    ensures *p == old(*p);
} by {
    loop {
        decreases 1;
        invariant *p == old(*p);
    }
    step_until(function.exit);
    close();
}

int32 g() {
    ensures result == 5;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
