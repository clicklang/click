# A step back by an unsigned long stays in the range

Stepping back by `z` adds `0 - (z as int64)`. The bounds show that the cast keeps
`z`, so `z <= n` shows that the pointer has not passed the start.

```c filename=a_step_back_by_an_unsigned_long_stays_in_the_range.c
int f(unsigned char *p, unsigned long n, unsigned long z) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *r = b + n;
    unsigned char *s = r - z;
    return 0;
}
```

```click
verifying "a_step_back_by_an_unsigned_long_stays_in_the_range.c";
int32 f(uint8* p, uint64 n, uint64 z) {
    views p[0..n];
    requires n <= 1000;
    requires z <= n;
    ensures result == 0;
}
```

```expect
pass
```
