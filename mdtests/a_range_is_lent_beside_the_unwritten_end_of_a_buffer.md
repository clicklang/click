# A range is lent beside the unwritten end of a buffer

The unwritten end of `buf` starts at a variable. `src` is lent beside it.

```c filename=t.c
void g(unsigned char *q, unsigned long n) {
    if (n > 0) {
        unsigned char t = q[0];
    }
}

int f(unsigned char *buf, unsigned char *src, unsigned long len, unsigned long n) {
    int i = 0;
    g(src, n);
    return 0;
}
```

```click
verifying "t.c";
void g(uint8* q, uint64 n) {
    views q[0..n];
    ensures 0 == 0;
}

int32 f(uint8* buf, uint8* src, uint64 len, uint64 n) {
    requires len <= 8;
    owns uninitialized(buf[len..8]);
    views src[0..n];
    ensures result == 0;
}
```

```expect
pass
```
