# A store and an update of the stored object are unsequenced

C11 6.5p2 makes this undefined: `q[n++]` is `n` itself.

```c filename=order.c
int f(void) { int n = 0; int *q = &n; q[n++] = 5; return n; }
```

```click
verifying "order.c";
int32 f() { ensures result == 5; }
```

```expect
fail: must be separate from `n`, updated without a sequence point between them
```
