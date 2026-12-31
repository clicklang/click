# A byte step by a narrowed sum past the range

`i + 9` may be `n + 9`, past the 8 bytes held when `n` is 1.

```c filename=step.c
int step(long *a, long n, unsigned long i) {
    unsigned char *b = (unsigned char *)(void *)a;
    unsigned char *c = b + (unsigned int)(i + 9);
    return 0;
}
```

```click
verifying "step.c";
int32 step(int64* a, int64 n, uint64 i) {
    owns a[0..n];
    requires 1 <= n;
    requires n <= 1000;
    requires i <= (n as uint64);
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
