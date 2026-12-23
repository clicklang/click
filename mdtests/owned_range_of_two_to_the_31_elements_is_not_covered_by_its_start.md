# A range of 2^31 elements is not covered by its first few

The 32-bit word `end - start` of the callee's range is negative. Read as a
length it fits inside any range with the same start, which would leave `p[0]`
outside the call's footprint.

```c filename=owned_range_of_two_to_the_31_e.c
void g(unsigned char *p) { p[0] = 7; }
int f(unsigned char *p) {
    p[0] = 5;
    g(p);
    return p[0];
}
```

```click
verifying "owned_range_of_two_to_the_31_e.c";

void g(uint8* p) { owns p[-1073741824..1073741824]; }

int32 f(uint8* p) {
    owns p[-1073741824..-1073741816];
    owns p[0..1];
    ensures result == 5;
}
```

```expect
fail: missing resource fact `owns p[-1073741824..1073741824]`
```
