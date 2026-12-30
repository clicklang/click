# A byte offset past an element count is refused

`i <= n` bounds the index, not the byte after it: with `n == 0` the range is
empty and `i + 1` leaves it.
`a_byte_offset_below_an_element_count_stays_in_the_range.md` steps to `i`.

```c filename=a_byte_offset_past_an_element_count_is_refused.c
int f(int *y, int i, int n) {
    unsigned char *b = (unsigned char *)(void *)y;
    unsigned char *q = b + i + 1;
    return 0;
}
```

```click
verifying "a_byte_offset_past_an_element_count_is_refused.c";
int32 f(int32* y, int32 i, int32 n) {
    owns y[0..n];
    requires 0 <= n;
    requires n <= 1000;
    requires 0 <= i;
    requires i <= n;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
