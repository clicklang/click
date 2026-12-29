# A member of 2 GiB or more is not inside a view of another member

A view of `n->x` shows nothing about `n->z`, however large `z` is.

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
int f(struct b *n) { int *p = n->z; return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    views n->x;
    ensures result == 0;
}
```

```expect
fail: access outside the subobject the pointer designates
```
