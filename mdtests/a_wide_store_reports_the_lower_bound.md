# A write needs the lower bound of its owned interval

```c filename=lower.c
void put(unsigned char *dst, unsigned char *out, unsigned long i, unsigned long n) {
    *out = 42;
}
```

```click
verifying "lower.c";
void put(uint8* dst, uint8* out, uint64 i, uint64 n) {
    requires 1u64 < n;
    requires i < n;
    owns dst[1u64..n];
    requires out == dst + i;
} by {
    step();
}
```

```expect
fail: required uint64 bound `to_integer(1u64) <= to_integer(i)`
```
