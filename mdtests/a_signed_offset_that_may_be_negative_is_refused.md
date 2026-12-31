# A signed offset that may be negative

Nothing says `0 <= z`.

```c filename=step.c
int step(unsigned char *p, unsigned long n, long z) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *r = b + z;
    return 0;
}
```

```click
verifying "step.c";
int32 step(uint8* p, uint64 n, int64 z) {
    requires n <= 1000u64;
    requires z <= (n as int64);
    views p[0..n];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
