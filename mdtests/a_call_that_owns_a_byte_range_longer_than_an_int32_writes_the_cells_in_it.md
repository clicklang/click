# A call that owns a byte range longer than an int32 writes the cells in it

The callee's range starts 2^31 bytes below `p - 1`, so `p[0]` is inside it and
the call writes it. The range's start relative to `p` is `-1 - 2^31`, which does
not fit in 32 bits; read as a residue it is positive, as if the range began
after `p`. The old value 3 must not survive the call.

```c filename=a_call_that_owns_a_byte_range_longer_than_an_int32_writes_the_cells_in_it.c
void write_next(unsigned char *q) {
    q[1] = 7;
}

int caller(unsigned char *p) {
    p[0] = 3;
    write_next(p - 1);
    return p[0];
}
```

```click
verifying "a_call_that_owns_a_byte_range_longer_than_an_int32_writes_the_cells_in_it.c";

void write_next(uint8* q) {
    owns q[-2147483648..10];
    ensures q[1] == 7;
}

int32 caller(uint8* p) {
    owns (p - 1)[-2147483648..10];
    ensures result == 3;
}
```

```expect
fail: result == 3; left side evaluated to at(statement(1).effect, p[0])
```
