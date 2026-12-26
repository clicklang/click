# A byte index within the written ints of an equal pointer is read

`p[0..2]` is eight written bytes, `z` is `p`, and `k` is at most 7.

```c filename=a_byte_index_within_the_written_ints_of_an_equal_pointer_is_read.c
int f(int *p, int k, unsigned char *z) { return (int)z[k] * 0; }
```

```click
verifying "a_byte_index_within_the_written_ints_of_an_equal_pointer_is_read.c";
int32 f(int32* p, int32 k, uint8* z) { requires 0 <= k and k <= 7; requires z == p as (uint8 *); owns p[0..2]; owns uninitialized(p[2..8]); ensures result == 0; }
```

```expect
pass
```
