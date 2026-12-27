# A loop may exchange the lengths of two resources

Each pass swaps `i` and `j`, and with them which resource covers which cells. The
cells in hand are the ones both cover afterwards, folded again or not.

```c filename=a_loop_may_exchange_the_lengths_of_two_resources.c
int folded(int *d, int k) {
    int i; int j; int t;
    i = 1; j = 0;
    while (k > 0) { t = i; i = j; j = t; k = k - 1; }
    return 1;
}
int open(int *d, int k) {
    int i; int j; int t;
    i = 1; j = 0;
    while (k > 0) { t = i; i = j; j = t; k = k - 1; }
    return 1;
}
```

```click
verifying "a_loop_may_exchange_the_lengths_of_two_resources.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 folded(int32* d, int32 k) { consumes d[0..1]; requires k >= 0; } by {
    step(); step(); step(); step(); step();
    fold(vec(&j, d)); fold(vec(&i, d));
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
    unfold(vec(&i, d)); unfold(vec(&j, d));
    step();
    close();
}
int32 open(int32* d, int32 k) { consumes d[0..1]; requires k >= 0; } by {
    step(); step(); step(); step(); step();
    fold(vec(&j, d)); fold(vec(&i, d));
    loop {
        owns vec(&i, d);
        owns vec(&j, d);
        invariant k >= 0;
        decreases k;
        maintain by {
            unfold(vec(&i, d)); unfold(vec(&j, d));
            step(); step(); step(); step();
            close();
        }
    }
    unfold(vec(&i, d)); unfold(vec(&j, d));
    step();
    close();
}
```

```expect
pass
```
