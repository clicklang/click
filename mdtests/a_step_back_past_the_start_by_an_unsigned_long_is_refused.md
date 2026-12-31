# A step back past the start by an unsigned long is refused

`z <= n + 1` allows one byte before the range.
`a_step_back_by_an_unsigned_long_stays_in_the_range.md` has the bound that holds.

```c filename=a_step_back_past_the_start_by_an_unsigned_long_is_refused.c
int f(unsigned char *p, unsigned long n, unsigned long z) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *r = b + n;
    unsigned char *s = r - z;
    return 0;
}
```

```click
verifying "a_step_back_past_the_start_by_an_unsigned_long_is_refused.c";
int32 f(uint8* p, uint64 n, uint64 z) {
    views p[0..n];
    requires n <= 1000;
    requires z <= n + 1;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
