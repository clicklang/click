# A fold shows that its range's bound is defined

The range has two elements whatever `*n` is, but `*n + 1` overflows here.

```c filename=run.c
int f(int *n, int *d) {
    *n = 2147483647;
    return 0;
}
```

```click
verifying "run.c";

resource counted(n: int32*, d: int32*) {
    owns *n;
    owns d[0..2 + 0 * (*n + 1)];
}

int32 f(int32* n, int32* d) {
    owns counted(n, d);
} by {
    unfold(counted(n, d));
    step();
    fold(counted(n, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: signed overflow
```
