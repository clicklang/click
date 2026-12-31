# An unsigned byte offset below a signed count stays in the range

`u <= (n as uint32)` compares in `unsigned`, as C does. The held range shows
`0 <= n`, so the conversion keeps `n`.

```c filename=an_unsigned_byte_offset_below_a_signed_count_stays_in_the_range.c
int f(int *p, int n, unsigned u) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + u;
    unsigned char *r = b + n;
    unsigned char *s = r - u;
    return 0;
}
```

```click
verifying "an_unsigned_byte_offset_below_a_signed_count_stays_in_the_range.c";
int32 f(int32* p, int32 n, uint32 u) {
    owns p[0..n];
    requires u <= (n as uint32);
    ensures result == 0;
}
```

```expect
pass
```
