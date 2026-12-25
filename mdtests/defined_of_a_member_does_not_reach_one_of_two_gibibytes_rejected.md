# `defined(&n->x)` says nothing of a member of 2 GiB or more

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
int f(struct b *n) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    requires defined(&n->x);
    ensures defined(n->z + 1);
}
```

```expect
fail: ensures defined((n->z + 1))
```
