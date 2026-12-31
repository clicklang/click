# A narrowed index that may be negative

`z` may be `UINT_MAX`: `(int)z` is then -1, and `end - (int)z` is past the end.

```c filename=step.c
int step(int *p, int n, unsigned long z) {
    unsigned char *end = (unsigned char *)(void *)(p + n);
    unsigned char *r = end - (int)z;
    return 0;
}
```

```click
verifying "step.c";
int32 step(int32* p, int32 n, uint64 z) {
    requires 0 <= n;
    requires n <= 1000;
    requires z <= 4294967295u64;
    views p[0..n];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
