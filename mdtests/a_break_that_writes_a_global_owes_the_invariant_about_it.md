# A `break` that writes a global owes the invariant about it

The write is to a global of a `do` loop, which leaves at its test or at the
`break`.

```c filename=a_break_that_writes_a_global_owes_the_invariant_about_it.c
int g;

void f(int n) {
    do {
        if (n == 1) {
            g = -1;
            break;
        }
        n = 0;
    } while (n);
}
```

```click
verifying "a_break_that_writes_a_global_owes_the_invariant_about_it.c";

void f(int32 n) {
    owns g;
    ensures g == old(g);
} by {
    loop {
        decreases 1;
        invariant g == old(g);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
