# A returned resource's range bound is shown defined

The caller would hold `counted` with a bound that overflows.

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
    consumes *n;
    consumes d[0..2];
    produces counted(n, d);
}
```

```expect
fail: missing resource fact `owns counted(n, d)`
```
