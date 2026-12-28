# Only the named copy source can supply unwritten bytes

The first view must be initialized. The second view supplies the copied
byte and may be unwritten. The destination begins initialized and loses
that status.

```c filename=source.c
void transfer(const unsigned char *other, unsigned long n, unsigned char *d, const unsigned char *s);
int read_copy(void) {
    unsigned char other = 1, d = 2, s;
    transfer(&other, 1, &d, &s);
    return d;
}
```

```click
verifying "source.c";
extern void transfer(const uint8* other, uint64 n, uint8* d, const uint8* s) {
    views other[0..n];
    owns uninitialized(d[0..n]);
    views uninitialized(s[0..n]);
    ensures old(representation(s[0..n])) == representation(d[0..n]);
}
int32 read_copy() { ensures result == 2; }
```

```expect
fail: read of uninitialized storage
```
