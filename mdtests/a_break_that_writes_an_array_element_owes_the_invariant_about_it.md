# A `break` that writes an array element owes the invariant about it

The written cell is `p[m]` for a parameter `m`, and the claim is about that element.
`a_break_keeps_the_invariant_about_a_cell_it_does_not_write.md` has the true claims about others.

```c filename=a_break_that_writes_an_array_element_owes_the_invariant_about_it.c
void f(int *p, int m, int n) {
    while (n) {
        p[m] = -1;
        break;
    }
}
```

```click
verifying "a_break_that_writes_an_array_element_owes_the_invariant_about_it.c";

void f(int32* p, int32 m, int32 n) {
    requires 0 <= m;
    requires m < 4;
    owns p[0..4];
    ensures p[m] == old(p[m]);
} by {
    loop {
        decreases 1;
        invariant p[m] == old(p[m]);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
