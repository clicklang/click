# A `nonnull` attribute on a defined function is refused

GCC at `-O2` deletes the null test in `test` and returns 2, so the claim that
`caller` returns 1 would be false.

```c filename=promise.c
__attribute__((nonnull)) int test(int *p) { if (p == 0) return 1; return 2; }
int caller(void) { return test(0); }
```

```click
verifying "promise.c";

int32 test(int32* p) { ensures p == 0 implies result == 1; }
int32 caller() { ensures result == 1; }
```

```expect
fail: function `test` is declared with the GNU attribute `nonnull`
```
