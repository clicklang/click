# A byte range through a pointer to pointer ends at its last byte

`owns o[0][0..3]` for `uint8 **o` owns bytes 0 to 2 of `*o`, so a store to
byte 3 is refused. The range's base used to be typed by its shape, and an
indexed base fell back to 4-byte `int32` elements: the range then covered
12 bytes and the store was accepted.

```c filename=a_byte_range_through_a_pointer_to_pointer_ends_at_its_last_byte.c
void store(unsigned char **o) {
    (*o)[3] = 5;
}
```

```click
verifying "a_byte_range_through_a_pointer_to_pointer_ends_at_its_last_byte.c";

void store(uint8 **o) {
    owns o[0..1];
    owns o[0][0..3];
    ensures true;
}
```

```expect
fail: missing resource fact `owns byte_offset(old(o[0]), 3)[0..1]`
```
