# A position in a member of 2 GiB or more is satisfiable

The size of `n->z` is unsigned here too, where the requirement forms the sum
without claiming it defined.

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
int f(struct b *n, int *y, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n, int32* y, int32 i) {
    requires y == n->z + i;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
