# A member 2 GiB into its struct is inside its own range

```c filename=run.c
struct b { int x; int z[536870911]; int w; int v[2]; };
int f(struct b *n) { return n->w; }
int g(struct b *n, int i) { int *p = n->v + i; return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    views n->w;
    ensures defined(&n->w);
    ensures result == n->w;
}

int32 g(struct b* n, int32 i) {
    requires defined(n->v + i);
    ensures 0 <= i and i <= 2;
}
```

```expect
pass
```
