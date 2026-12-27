# Every element of a struct array has unwritten padding

Byte 9 is the first padding byte of `s[1]`, whatever `n` is.

```c filename=padding.c
struct record { char c; int x; };

int f(const struct record *s, int n) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    return p[9];
}
```

```click
verifying "padding.c";
int32 f(const struct record* s, int32 n) {
    requires 2 <= n;
    requires n < 100;
    views s[0..n];
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
