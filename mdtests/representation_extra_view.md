# An unrelated view still needs initialized storage

```c filename=source.c
void transfer(const unsigned char *other, unsigned long n, unsigned char *d, const unsigned char *s);
int read_copy(void) {
    unsigned char other, d = 2, s = 1;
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
fail: resource clause 1 of 3 holds its range as initialized
```
