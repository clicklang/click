# A stride wider than an element leaves the range

`i <= n` keeps steps of up to four bytes in a range of `n` four-byte elements.
A `long *` steps by eight, and at `i == n` that is twice the range.
`a_byte_offset_below_an_element_count_stays_in_the_range.md` steps by one byte.

```c filename=a_stride_wider_than_an_element_leaves_the_range.c
int f(int *y, int i, int n) {
    long *b = (long *)(void *)y;
    long *q = b + i;
    return 0;
}
```

```click
verifying "a_stride_wider_than_an_element_leaves_the_range.c";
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
