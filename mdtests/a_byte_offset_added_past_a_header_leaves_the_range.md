# A byte offset added past a header leaves the range

`i <= n` bounds the byte `i` from the start of the range, not from eight bytes
into it: with `n == 2` and `i == 2` the pointer is ten bytes into a range of
eight. `a_byte_offset_below_an_element_count_stays_in_the_range.md` starts at
the range.

```c filename=a_byte_offset_added_past_a_header_leaves_the_range.c
int f(int *y, int i, int n) {
    unsigned char *b = (unsigned char *)(void *)y;
    unsigned char *r = b + 8;
    unsigned char *q = r + i;
    return 0;
}
```

```click
verifying "a_byte_offset_added_past_a_header_leaves_the_range.c";
int32 f(int32* y, int32 i, int32 n) {
    owns y[0..n];
    requires 2 <= n;
    requires n <= 1000;
    requires 0 <= i;
    requires i <= n;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
