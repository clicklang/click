# `defined(q + k)` of a `void *` needs its object

```c filename=run.c
int gx;
int g(void *q) { return 0; }
int top(void) { return g(&gx); }
```

```click
verifying "run.c";

int32 g(void* q) { ensures defined(q + 1000); }
int32 top() { ensures 0 == 1; }
```

```expect
fail: defined((q + 1000))
```
