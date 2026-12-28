# A position inside a block of `n` bytes is formed



```c filename=run.c
void *malloc(unsigned long);
void free(void *);
struct b { int x; int z[6]; int w; };
int f(int n, int i) {
    struct b *p = malloc(n);
    if (p == 0) return 0;
    int *q = p->z;
    int *r = q + 1;
    int *t = p->z + i;
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 n, int32 i) {
    requires 32 <= n;
    requires 0 <= i and i <= 6;
    ensures result == 0;
}
```

```expect
pass
```
