# C cannot select a member that ends 2 GiB past the viewed one

```c filename=run.c
struct b { int x; int z[536870911]; int w; int v[2]; };
int f(struct b *n) { int *p = &n->w; return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    views n->z[0..1];
    ensures result == 0;
}
```

```expect
fail: access outside the subobject the pointer designates
```
