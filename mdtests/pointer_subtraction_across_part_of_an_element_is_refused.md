# Subtracting pointers part of an element apart is refused

`a` and `b` are four bytes apart, half a `long`, so no array holds both
(C11 6.5.6p9). GCC and Clang give -1 without optimization, not the 0 that
`d / 8` gives.

```c filename=t.c
int f(void) {
    int m[4];
    long *a = (long *)(void *)m;
    long *b = (long *)(void *)(m + 1);
    long d = (long)((unsigned long)a - (unsigned long)b);
    long e = d / 8;
    long g = a - b;
    return g == e;
}
```

```click
verifying "t.c";

int32 f() {
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
