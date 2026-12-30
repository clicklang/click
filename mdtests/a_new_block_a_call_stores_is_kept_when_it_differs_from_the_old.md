# A new block a call stores is kept when it differs from the old

`o[0] != p` says that the block at `p` did not come back, so it is freed. The new
one in `o[0]` is still the caller's.

```c filename=t.c
void renew(int **o, int *p);
void drop(int *p);
int f(int **a, int *p) {
    renew(a, p);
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

extern void renew(int32** o, int32* p) {
    owns o[0..1];
    consumes block(p);
    produces block(o[0]);
    ensures o[0] != p;
}

extern void drop(int32* p) {
    consumes block(p);
}

int32 f(int32** a, int32* p) {
    owns a[0..1];
    consumes block(p);
    ensures result == 0;
}
```

```expect
pass
```
