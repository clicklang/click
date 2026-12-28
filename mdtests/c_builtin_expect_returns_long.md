# `__builtin_expect` returns its value as `long`

For an `unsigned int` zero, `__builtin_expect(x, 0) - 1` is -1 rather than
4294967295, and `ULONG_MAX` becomes -1. The builtin is 8 bytes wide.

```c filename=expect.c
int f(unsigned int x, unsigned long y) {
    if (__builtin_expect(x, 0) - 1 > 0) return 1;
    if (__builtin_expect(y, 0) >= 0) return 2;
    return (int)sizeof(__builtin_expect(x, 0));
}
```

```click
verifying "expect.c";
int32 f(uint32 x, uint64 y) {
    requires x == 0u32;
    requires y == 18446744073709551615u64;
    ensures result == 8;
}
```

```expect
pass
```
