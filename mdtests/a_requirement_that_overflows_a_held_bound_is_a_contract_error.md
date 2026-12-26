# A requirement that overflows a held bound is a contract error

No caller can hold `counted` when `*n` is the largest `int`.

```c filename=run.c
int f(int *n, int *d) {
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
    requires *n == 2147483647;
    ensures result == 0;
}
```

```expect
fail: segment end produced undefined behavior: signed overflow
```
