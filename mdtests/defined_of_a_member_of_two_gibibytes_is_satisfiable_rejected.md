# A member of 2 GiB or more has a positive size

`n->z` has 2^31 bytes, which no signed 32-bit integer holds. Its size is
unsigned, so `defined(n->z + i)` is a range of `i`, not a contradiction.

```c filename=run.c
struct b { int x; int z[536870912]; int w; };
int f(struct b *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n, int32 i) {
    requires defined(n->z + i);
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
