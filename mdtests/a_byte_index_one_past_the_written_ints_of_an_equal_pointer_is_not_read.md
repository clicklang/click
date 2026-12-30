# A byte index one past the written ints of an equal pointer is not read

Byte 8 is the first of `p[2]`, which may be unwritten.

```c filename=a_byte_index_one_past_the_written_ints_of_an_equal_pointer_is_not_read.c
int f(int *p, int k, unsigned char *z) { return (int)z[k] * 0; }
```

```click
verifying "a_byte_index_one_past_the_written_ints_of_an_equal_pointer_is_not_read.c";
int32 f(int32* p, int32 k, uint8* z) { requires 0 <= k and k <= 8; requires z == p as (uint8 *); owns p[0..2]; owns uninitialized(p[2..8]); ensures result == 0; }
```

```expect
fail: read of uninitialized storage
```
