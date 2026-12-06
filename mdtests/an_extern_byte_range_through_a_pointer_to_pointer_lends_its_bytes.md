# An extern byte range through a pointer to pointer lends its bytes

An `extern` function has no C definition: its contract's names are what its
Click signature declares. `owns o[0][0..3]` for `uint8 **o` there owns three
bytes of `*o`, so a caller holding three bytes can make the call. The range
used to be typed by the shape of its base `o[0]`, which fell back to 4-byte
`int32` elements and asked the caller for 12 bytes.

```c filename=an_extern_byte_range_through_a_pointer_to_pointer_lends_its_bytes.c
void fill(unsigned char **o);

void caller(unsigned char *p) {
    unsigned char *q = p;
    fill(&q);
}
```

```click
verifying "an_extern_byte_range_through_a_pointer_to_pointer_lends_its_bytes.c";

extern void fill(uint8 **o) {
    owns o[0..1];
    owns o[0][0..3];
}

void caller(uint8 *p) {
    owns p[0..3];
    ensures true;
}
```

```expect
pass
```
