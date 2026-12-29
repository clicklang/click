# A call that returns no copy of a resource writes nothing

`give(p, 0)` returns `written(p)` no times, so nobody wrote `p[0]`.

```c filename=a_call_that_returns_no_copy_of_a_resource_writes_nothing.c
void give(int *q, int k);
int f(int *p) { give(p, 0); return p[0]; }
```

```click
verifying "a_call_that_returns_no_copy_of_a_resource_writes_nothing.c";

resource written(q: int32*) { owns q[0..1]; }
resource unwritten(q: int32*) { owns uninitialized(q[0..1]); }
extern void give(int32* q, int32 k) { requires 0 <= k; produces k of written(q); }

int32 f(int32* p) {
    consumes uninitialized(p[0..1]);
    produces uninitialized(p[0..1]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
