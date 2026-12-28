# A member of 2 GiB or more is inside its own range

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
int f(struct b *n) { int *p = n->z; return n->z[7]; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    views n->z[0..600000000];
    ensures result == n->z[7];
}
```

```expect
pass
```
