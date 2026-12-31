# A byte step by a narrowed difference states its bound

`(unsigned int)(i - 2)` is at most 998, below the `8 * n` bytes held.

```c filename=step.c
int step(long *a, long n, unsigned long i) {
    unsigned char *b = (unsigned char *)(void *)a;
    unsigned char *c = b + (unsigned int)(i - 2);
    return 0;
}
```

```click
verifying "step.c";
int32 step(int64* a, int64 n, uint64 i) {
    owns a[0..n];
    requires 1 <= n;
    requires n <= 1000;
    requires 2 <= i;
    requires i <= (n as uint64);
    ensures result == 0;
}
```

```expect
pass
```
