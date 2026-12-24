# A symbolic range whose length wraps is not covered

The fact bounds the wrapped word of `b - a`, not the number of elements in
`p[a..b]`: at `a == -1073741824` and `b == 1073741824` that word is negative.

```c filename=symbolic_range_whose_length_wr.c
void g(unsigned char *p, int a, int b) { p[0] = 7; }
int f(unsigned char *p, int a, int b) {
    p[0] = 5;
    g(p, a, b);
    return p[0];
}
```

```click
verifying "symbolic_range_whose_length_wr.c";

void g(uint8* p, int32 a, int32 b) {
    requires a <= 0 and 0 < b;
    owns p[a..b];
}

int32 f(uint8* p, int32 a, int32 b) {
    requires a < -8 and 0 < b;
    requires (((b as uint32) - (a as uint32)) as int32) <= 8;
    owns p[a..a + 8];
    owns p[0..1];
    ensures result == 5;
}
```

```expect
fail: missing resource fact `owns p[a..b]`
```
