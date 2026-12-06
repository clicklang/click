# A uint16 range through a pointer to pointer steps by two bytes

`owns o[0][0..3]` for `uint16 **o` owns three `uint16` cells of `*o`. A
store to element 2 reads back, and the caller lends exactly those six bytes.
The range's element used to be guessed from the shape of its base `o[0]`,
which gave 4-byte `int32` cells.

```c filename=a_uint16_range_through_a_pointer_to_pointer_steps_by_two_bytes.c
void store(unsigned short **o) {
    (*o)[2] = 7;
}

void caller(unsigned short *p) {
    unsigned short *q = p;
    store(&q);
}
```

```click
verifying "a_uint16_range_through_a_pointer_to_pointer_steps_by_two_bytes.c";

void store(uint16 **o) {
    owns o[0..1];
    owns o[0][0..3];
    ensures o[0][2] == (7 as uint16);
}

void caller(uint16 *p) {
    owns p[0..3];
    ensures true;
}
```

```expect
pass
```
