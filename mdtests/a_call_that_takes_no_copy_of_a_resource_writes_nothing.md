# A call that takes no copy of a resource writes nothing

`write_each(p, 0)` takes `unwritten(p)` no times and returns `written(p)` no times.

```c filename=a_call_that_takes_no_copy_of_a_resource_writes_nothing.c
void write_each(int *q, int k);
int f(int *p) { write_each(p, 0); return p[0]; }
```

```click
verifying "a_call_that_takes_no_copy_of_a_resource_writes_nothing.c";

resource written(q: int32*) { owns q[0..1]; }
resource unwritten(q: int32*) { owns uninitialized(q[0..1]); }
extern void write_each(int32* q, int32 k) {
    requires 0 <= k;
    consumes k of unwritten(q);
    produces k of written(q);
}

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
