# An unsigned byte offset below a negative count is refused

`n` may be `-1`, and then `n as uint32` is 4294967295: the bound allows a step
far past the stated position.
`an_unsigned_byte_offset_below_a_signed_count_stays_in_the_range.md` holds a
range, which shows `0 <= n`.

```c filename=an_unsigned_byte_offset_below_a_negative_count_is_refused.c
int f(unsigned char *p, int n, unsigned u) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + u;
    return 0;
}
```

```click
verifying "an_unsigned_byte_offset_below_a_negative_count_is_refused.c";
int32 f(uint8* p, int32 n, uint32 u) {
    requires defined((p as (uint8*)) + n);
    requires u <= (n as uint32);
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
