# A range split by a call is read through an equal pointer

A call on `a + 1` takes `a[1]` out of `a[1..5]`. When the call returns, the
pieces are `a[1..5]` again, not `(a + 1)[0..4]`, so `d[2]` with `d == a` still
stays inside the array.

```c filename=a_range_split_by_a_call_is_read_through_an_equal_pointer.c
void touch(unsigned char *cell);

int after_the_first(unsigned char *a, unsigned char *d) {
    touch(a + 1);
    return d[2];
}

int after_a_middle_one(unsigned char *a, unsigned char *d) {
    touch(a + 3);
    return d[2] + d[4];
}

int by_the_equal_name(unsigned char *a, unsigned char *d) {
    touch(d + 1);
    return a[2] + d[2];
}
```

```click
verifying "a_range_split_by_a_call_is_read_through_an_equal_pointer.c";

extern void touch(uint8 *cell) {
    owns cell[0..1];
}

int32 after_the_first(uint8 *a, uint8 *d) {
    requires d == a;
    owns a[1..5];
}

int32 after_a_middle_one(uint8 *a, uint8 *d) {
    requires d == a;
    owns a[1..5];
}

int32 by_the_equal_name(uint8 *a, uint8 *d) {
    requires d == a;
    owns a[1..5];
}
```

```expect
pass
```
