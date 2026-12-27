# A view is read beside unwritten bytes of unknown length

```c filename=a_view_is_read_beside_unwritten_bytes_of_unknown_length.c
int f(unsigned char *p, unsigned char *r, const unsigned char *z, int n) {
    p[0] = z[7]; r[1] = z[2]; return z[1] * 0 + p[0] * 0;
}
```

```click
verifying "a_view_is_read_beside_unwritten_bytes_of_unknown_length.c";

int32 f(uint8* p, uint8* r, const uint8* z, int32 n) {
    requires 8 <= n and n < 50;
    owns uninitialized(p[0..n]);
    owns uninitialized(r[0..n]);
    views z[0..n];
    ensures result == 0;
}
```

```expect
pass
```
