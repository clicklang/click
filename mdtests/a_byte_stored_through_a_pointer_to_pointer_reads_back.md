# A byte stored through a pointer to pointer reads back

`owns o[0][0..3]` for `uint8 **o` owns three `uint8` cells: the range's base
`o[0]` is a `uint8 *`. A byte stored through `(*o)[0]` reads back. The range
used to be seeded as `int32` cells, because its base's type was guessed from
its shape and an indexed base fell back to `int32`; the stored byte was then
not visible to the postcondition.

```c filename=a_byte_stored_through_a_pointer_to_pointer_reads_back.c
void store(unsigned char **o) {
    (*o)[0] = 5;
}
```

```click
verifying "a_byte_stored_through_a_pointer_to_pointer_reads_back.c";

void store(uint8 **o) {
    owns o[0..1];
    owns o[0][0..3];
    ensures o[0][0] == 5u8;
}
```

```expect
pass
```
