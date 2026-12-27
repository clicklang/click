# A call shows that the whole member lies in a smaller global

`g` passes a 4-byte global as a 28-byte struct. Nothing is read through it, so
the C is defined, but `defined(n->z)` is false there. Were the call accepted,
`f`'s true conclusion would contradict the size of `gx` and prove `0 == 1`.

```c filename=run.c
struct n { int z[7]; };

int gx;

int f(struct n *n) {
    return 0;
}

int g(void) {
    return f((struct n *)(void *)&gx);
}
```

```click
verifying "run.c";

int32 f(struct n* n) {
    requires defined(n->z);
    ensures defined((n as (int32*)) + 6);
    ensures result == 0;
}

int32 g() {
    ensures 0 == 1;
}
```

```expect
fail: `defined(((&gx as (void *)) as (struct n *))->z)`
```
