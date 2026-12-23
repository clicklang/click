# Subtracting pointers an unknown byte offset apart is refused

Nothing says that `k` is a multiple of four.

```c filename=t.c
int f(char *p, int k) {
    int *a = (int *)(void *)p;
    int *b = (int *)(void *)(p + k);
    long d = (long)((unsigned long)a - (unsigned long)b);
    long e = d / 4;
    long g = a - b;
    return g == e;
}
```

```click
verifying "t.c";

int32 f(char* p, int32 k) {
    requires 0 <= k and k <= 4;
    views p[0..8];
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
