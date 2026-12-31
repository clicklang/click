# A byte offset below an element count stays in the range

The range holds `n` elements of four bytes, so `i <= n` puts the byte `i` in it.
The facts bound `i` by the count, with no product written.

```c filename=a_byte_offset_below_an_element_count_stays_in_the_range.c
int f(int *y, int i, int n) {
    unsigned char *b = (unsigned char *)(void *)y;
    unsigned char *q = b + i;
    return 0;
}
```

```click
verifying "a_byte_offset_below_an_element_count_stays_in_the_range.c";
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
pass
```
