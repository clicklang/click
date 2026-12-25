# A byte range longer than an int32 keeps the callee's postcondition

The true claim about the program in
`a_call_that_owns_a_byte_range_longer_than_an_int32_writes_the_cells_in_it.md`:
the call writes 7 to `p[0]`.

```c filename=a_byte_range_longer_than_an_int32_keeps_the_callees_postcondition.c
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
verifying "a_byte_range_longer_than_an_int32_keeps_the_callees_postcondition.c";

void write_next(uint8* q) {
    owns q[-2147483648..10];
    ensures q[1] == 7;
}

int32 caller(uint8* p) {
    owns (p - 1)[-2147483648..10];
    ensures result == 7;
}
```

```expect
pass
```
