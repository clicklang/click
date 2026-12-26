# A loop body shows a kept resource's range bound defined

The next iteration would hold `counted` with a bound that overflows.

```c filename=run.c
int f(int *n, int *d, int c) {
    while (c > 0) {
        c = c - 1;
        *n = 2147483647;
    }
    return 0;
}
```

```click
verifying "run.c";

resource counted(n: int32*, d: int32*) {
    owns *n;
    owns d[0..2 + 0 * (*n + 1)];
}

int32 f(int32* n, int32* d, int32 c) {
    owns counted(n, d);
} by {
    loop {
        owns counted(n, d);
        decreases c;
        maintain by {
            step();
            unfold(counted(n, d));
            step();
            fold(counted(n, d));
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: signed overflow
```
