# A block named by a viewed cell is kept when a call frees another

`tidy` only views `o[0]`, so the cell still names the same block after `p` is freed.

```c filename=t.c
void tidy(int **o, int *p);
void drop(int *p);
int f(int **a, int *p) {
    tidy(a, p);
    drop(a[0]);
    return 0;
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
    owns block(o[0]);
}

extern void drop(int32* p) {
    consumes block(p);
}

int32 f(int32** a, int32* p) {
    owns a[0..1];
    consumes block(a[0]);
    consumes block(p);
    ensures result == 0;
}
```

```expect
pass
```
