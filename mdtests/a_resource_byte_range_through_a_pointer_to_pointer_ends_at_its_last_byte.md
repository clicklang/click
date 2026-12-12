# A resource byte range through a pointer to pointer ends at its last byte

A resource body's clauses name the resource's parameters at their declared
types. `owns o[0][0..3]` in `buf(o: uint8**)` owns bytes 0 to 2 of `*o`, so
a store to byte 3 after unfolding `buf(o)` is refused. The range's element
used to be guessed from the shape of its base `o[0]`, which fell back to
4-byte `int32` elements and covered 12 bytes.

```c filename=a_resource_byte_range_through_a_pointer_to_pointer_ends_at_its_last_byte.c
void store(unsigned char **o) {
    (*o)[3] = 5;
}
```

```click
verifying "a_resource_byte_range_through_a_pointer_to_pointer_ends_at_its_last_byte.c";
resource buf(o: uint8**) { owns o[0..1]; owns o[0][0..3]; }
void store(uint8 **o) {
    owns buf(o);
} by { unfold(buf(o)); step(); fold(buf(o)); }
```

```expect
fail: missing resource fact `owns byte_offset(old(o[0]), 3)[0..1]`
```
