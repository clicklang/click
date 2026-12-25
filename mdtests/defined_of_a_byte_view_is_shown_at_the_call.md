# A call shows that a byte view stays in its object

`f` steps through the bytes it was promised. `top` knows the object, and `g` holds a range of it.

```c filename=run.c
int gx;
int f(int *y, int i) {
    unsigned char *p = (unsigned char *)(void *)y + i;
    return 0;
}
int top(void) { return f(&gx, 4); }
int g(int *z, int n, int k) { return f(z, k); }
void *next(void *q, int i) { return q + i; }
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) {
    requires defined((y as (uint8*)) + i);
    ensures result == 0;
}

int32 top() { ensures result == 0; }

int32 g(int32* z, int32 n, int32 k) {
    views z[0..n];
    requires 0 <= n and n <= 100;
    requires 0 <= k and k <= n * 4;
    ensures result == 0;
}

void* next(void* q, int32 i) {
    requires defined(q + i);
    ensures result == q + i;
}
```

```expect
pass
```
