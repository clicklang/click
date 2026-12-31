# A step back from a `long` count by an `unsigned long`

The word of `k` is at most the word of a nonnegative `n`, so `k` keeps its value
as a signed index and `e - k` stays in the range.

```c filename=step.c
int before_end(unsigned char *p, long n, unsigned long k) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *e = b + n;
    e = e - k;
    return 0;
}
```

```click
verifying "step.c";
int32 before_end(uint8* p, int64 n, uint64 k) {
    requires 0 <= n;
    requires k <= (n as uint64);
    views p[0..n];
    ensures result == 0;
}
```

```expect
pass
```
