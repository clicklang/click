# `__builtin_expect` does not keep an unsigned type

The value is converted to `long`, so a compiled `f(0)` returns 0. The builtin
used to keep its operand's type, and this false claim verified.

```c filename=expect.c
int f(unsigned int x) {
    if (__builtin_expect(x, 0) - 1 > 0) return 1;
    return 0;
}
```

```click
verifying "expect.c";
int32 f(uint32 x) { requires x == 0u32; ensures result == 1; }
```

```expect
fail: unclosed goal
```
