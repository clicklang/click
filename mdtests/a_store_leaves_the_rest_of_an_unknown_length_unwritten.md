# A store leaves the rest of an unknown length unwritten

`z` is `p`, found through two pointers that are read from memory. `f` writes
only `p[0]`.

```c filename=a_store_leaves_the_rest_of_an_unknown_length_unwritten.c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long n) {
    p[0] = 1; return z[3] * 0;
}
```

```click
verifying "a_store_leaves_the_rest_of_an_unknown_length_unwritten.c";

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 n) {
    requires pp[0] == p;
    requires qq == pp;
    requires z == qq[0];
    requires 4 <= n and n < 50;
    owns uninitialized(p[0u64..n]);
    owns pp[0..1];
    ensures result == 0;
}
```

```expect
fail: read of uninitialized storage
```
