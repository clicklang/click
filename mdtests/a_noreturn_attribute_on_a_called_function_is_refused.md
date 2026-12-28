# A `noreturn` attribute on a called function is refused

GCC emits nothing after the call to `stop`, even at `-O0`. `stop` returns, so
`caller` runs off its end instead of returning 3.

```c filename=promise.c
void stop(void) __attribute__((noreturn));
int caller(void) { stop(); return 3; }
```

```click
verifying "promise.c";

extern void stop() { ensures 0 == 0; }
int32 caller() { ensures result == 3; }
```

```expect
fail: function `stop` is declared with the GNU attribute `noreturn`
```
