# An attribute that a later declaration adds to a called function is refused

Compilers apply an attribute to the function, whichever declaration carries it.

```c filename=promise.c
int test(int *p);
int caller(void) { return test(0); }
int test(int *p) __attribute__((nonnull));
```

```click
verifying "promise.c";

extern int32 test(int32* p) { ensures result == 1; }
int32 caller() { ensures result == 1; }
```

```expect
fail: function `test` is declared with the GNU attribute `nonnull`
```
