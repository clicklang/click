# A block of `n` bytes bounds a position in its struct's member

`n` need not be a whole number of elements. The block then stated no bound,
and `q + 1` lies eight bytes into a block of four.

```c filename=run.c
void *malloc(unsigned long);
void free(void *);
struct b { int x; int z[6]; int w; };
int f(int n) {
    struct b *p = malloc(n);
    if (p == 0) return 0;
    int *q = p->z;
    int *r = q + 1;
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
