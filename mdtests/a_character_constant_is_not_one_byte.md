# A character constant is not one byte

`sizeof('a')` is `sizeof(int)`, so the divisor is zero.

```c filename=constant.c
int divided(void) { return 10 / (sizeof('a') - 4); }
```

```click
verifying "constant.c";
int32 divided() { ensures result == result; }
```

```expect
fail: undefined behavior
```
