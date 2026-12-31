# A signed offset bounded by a cast unsigned count

The count fits in `int64`, so its signed reading is its value.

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
    requires 0i64 <= z;
    requires z <= (n as int64);
    views p[0..n];
    ensures result == 0;
}
```

```expect
pass
```
