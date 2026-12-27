# A block a call stores is kept when the call frees another

`put` takes the blocks at `p` and `q`, frees one and leaves `q` in `o[0]`. Ending a
block changes no byte of another, so `a[0]` is the pointer the call left there.

```c filename=t.c
void put(int **o, int *p, int *q);
void drop(int *p);
int f(int **a, int *p, int *q) {
    put(a, p, q);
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

extern void put(int32** o, int32* p, int32* q) {
    owns o[0..1];
    consumes block(p);
    consumes block(q);
    produces block(o[0]);
    ensures o[0] == q;
}

extern void drop(int32* p) {
    consumes block(p);
}

int32 f(int32** a, int32* p, int32* q) {
    owns a[0..1];
    consumes block(p);
    consumes block(q);
    ensures result == 0;
}
```

```expect
pass
```
