# A viewed cell that holds a block a call frees is not usable

`tidy` frees the block at `p` and cannot write `o[0]`, which still holds `p`.

```c filename=t.c
void tidy(int **o, int *p);
int f(int **a, int *p) {
    tidy(a, p);
    return a[0] == 0;
}
```

```click
verifying "t.c";

resource block(p: int32*) {
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

extern void tidy(int32** o, int32* p) {
    views o[0..1];
    consumes block(p);
}

int32 f(int32** a, int32* p) {
    owns a[0..1];
    consumes block(p);
    requires a[0] == p;
}
```

```expect
fail: use of a pointer into a freed allocation
```
