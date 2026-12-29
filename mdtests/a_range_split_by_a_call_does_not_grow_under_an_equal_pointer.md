# A range split by a call does not grow under an equal pointer

`a[1..5]` comes back whole after the call, over `a`. The cell `a[0]` before it
is still not held, by either name.

```c filename=a_range_split_by_a_call_does_not_grow_under_an_equal_pointer.c
void touch(unsigned char *cell);

int before(unsigned char *a, unsigned char *d) {
    touch(a + 1);
    return d[0];
}
```

```click
verifying "a_range_split_by_a_call_does_not_grow_under_an_equal_pointer.c";

extern void touch(uint8 *cell) {
    owns cell[0..1];
}

int32 before(uint8 *a, uint8 *d) {
    requires d == a;
    owns a[1..5];
}
```

```expect
fail: missing resource fact `views d[0]`
```
