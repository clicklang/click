# `defined(a + 1000)` is not proved

An array of two elements has no element 1000, so the C sum is undefined.

```c filename=run.c
int f(void) { int a[2]; a[0] = 1; return 0; }
```

```click
verifying "run.c";

int32 f() { ensures result == 0; } by {
    step(); step();
    have defined(a + 1000) by { close(); }
    step_until(function.exit); close();
}
```

```expect
fail: cannot claim pointer arithmetic
```
