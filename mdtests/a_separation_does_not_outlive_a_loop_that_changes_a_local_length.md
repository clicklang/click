# A containment does not outlive a loop that changes a local length

The C never takes the address of `i`, but the proof folds its cell into
`vec(&i, d)`. The loop sets `i` to 0 by name, so `vec(&i, d)` no longer covers
`d[0]` after it.

```c filename=a_separation_does_not_outlive_a_loop_that_changes_a_local_length.c
int f(int *d, int k) {
    int i;
    i = 1;
    while (k > 0) {
        i = 0;
        k = k - 1;
    }
    return 1;
}
```

```click
verifying "a_separation_does_not_outlive_a_loop_that_changes_a_local_length.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* d, int32 k) {
    consumes d[0..1];
    requires k >= 0;
    ensures result == 1;
} by {
    step();
    step();
    fold(vec(&i, d));
    observe(vec(&i, d));
    have contains(vec(&i, d), memory(*d)) by close();
    loop {
        invariant k >= 0;
        decreases k;
        owns vec(&i, d);
        maintain by {
            unfold(vec(&i, d));
            step();
            step();
            fold(vec(&i, d));
            close();
        }
    }
    have contains(vec(&i, d), memory(*d)) by close();
    unfold(vec(&i, d));
    step();
    close();
}
```

```expect
fail: could not establish `contains(vec(&i, d), memory(d[0..1]))`
```
