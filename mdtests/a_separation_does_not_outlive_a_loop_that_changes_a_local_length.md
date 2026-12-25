# A containment does not outlive a loop that changes a local length

The C never takes the address of `i`, but the proof folds its cell into
`vec(&i, d)`. Each pass swaps `i` and `j` by name, so after the loop
`vec(&i, d)` need not cover `d[0]`.

```c filename=a_separation_does_not_outlive_a_loop_that_changes_a_local_length.c
int f(int *d, int k) {
    int i; int j; int t;
    i = 1; j = 0;
    while (k > 0) { t = i; i = j; j = t; k = k - 1; }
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
    step(); step(); step(); step(); step();
    fold(vec(&j, d)); fold(vec(&i, d));
    observe(vec(&i, d));
    have contains(vec(&i, d), memory(*d)) by close();
    loop {
        owns vec(&i, d);
        owns vec(&j, d);
        invariant k >= 0;
        decreases k;
        maintain by {
            unfold(vec(&i, d)); unfold(vec(&j, d));
            step(); step(); step(); step();
            fold(vec(&i, d)); fold(vec(&j, d));
            close();
        }
    }
    have contains(vec(&i, d), memory(*d)) by close();
    unfold(vec(&i, d)); unfold(vec(&j, d));
    step();
    close();
}
```

```expect
fail: could not establish `contains(vec(&i, d), memory(d[0..1]))`
```
