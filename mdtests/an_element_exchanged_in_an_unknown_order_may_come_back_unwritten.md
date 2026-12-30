# An element exchanged in an unknown order may come back unwritten

`fill` hands `d` back without saying that it is written. Nothing says where in
the array `a[i]` lies, so the array comes back whole and no longer counts as
written.

```c filename=fill.c
void fill(unsigned char *d, const unsigned char *s);
void f(unsigned char *a, int i, int j) { fill(a + i, a + j); }
```

```click
import click::separation;

verifying "fill.c";

extern void fill(uint8* d, const uint8* s) {
    views s[0..1];
    consumes uninitialized(d[0..1]);
    produces uninitialized(d[0..1]);
}

void f(uint8* a, int32 i, int32 j) {
    requires 0 <= i and i < 8;
    requires 0 <= j and j < 8;
    requires i != j;
    owns a[0..8];
} by {
    apply(separation::separate_elements(a, i, j));
    step();
    step();
    close();
}
```

```expect
fail: the function produces `a[0..8]` as initialized memory, but has not initialized every byte of it
```
