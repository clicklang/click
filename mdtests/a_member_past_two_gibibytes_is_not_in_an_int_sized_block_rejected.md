# A member 2 GiB into its struct is not in a block with an `int` size

Four bytes hold no `p->w`. The offset does not fit an `int32`, so it was not
compared with the size at all.

```c filename=run.c
void *malloc(unsigned long);
void free(void *);
struct b { int x; int z[600000000]; int w; };
int f(int n) {
    struct b *p = malloc(n);
    if (p == 0) return 0;
    int *q = &p->w;
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 n) {
    requires n == 4;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
