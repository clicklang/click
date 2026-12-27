# A smaller source view cannot authorize the declared copy

```c filename=noop.c
void noop(unsigned char *d, const unsigned char *s, unsigned long n) {}
```

```click
verifying "noop.c";
void noop(uint8* d, const uint8* s, uint64 n) {
    views s[0..1];
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}
```

```expect
fail: `ensures representation(d, 0, n) == old(representation(s, 0, n))` failed
```
