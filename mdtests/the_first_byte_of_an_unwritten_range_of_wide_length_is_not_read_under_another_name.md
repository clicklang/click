# The first byte of an unwritten range of wide length is not read under another name

The unwritten bytes start at `p[2]` and run to a length of 64 bits. `z` is `p`.

```c filename=t.c
int f(unsigned char *p, unsigned char *z, unsigned long n) {
    return z[2];
}
```

```click
verifying "t.c";
int32 f(uint8* p, uint8* z, uint64 n) {
    requires z == p;
    requires 4 <= n and n < 50;
    owns p[0..2];
    owns uninitialized(p[2..n]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
