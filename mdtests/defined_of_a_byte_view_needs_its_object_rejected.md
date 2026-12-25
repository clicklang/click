# `defined(...)` of a byte view needs its object

Inside `f` the claim was true for every `i`, and at the call it was false.

```c filename=run.c
int gx;
int f(int *y, int i) { return 0; }
int top(void) { return f(&gx, 1000000); }
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) { ensures defined((y as (uint8*)) + i); }
int32 top() { ensures 0 == 1; }
```

```expect
fail: defined((y as (uint8 *) + i))
```
