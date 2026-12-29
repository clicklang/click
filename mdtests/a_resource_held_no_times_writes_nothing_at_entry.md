# A resource held no times writes nothing at entry

With `k == 0`, holding `k of written(p)` says nothing about `p[0]`.

```c filename=a_resource_held_no_times_writes_nothing_at_entry.c
int f(int *p, int k) { return p[0]; }
```

```click
verifying "a_resource_held_no_times_writes_nothing_at_entry.c";

resource written(q: int32*) { owns q[0..1]; }

int32 f(int32* p, int32 k) {
    requires 0 <= k;
    requires k == 0;
    consumes k of written(p);
    consumes uninitialized(p[0..1]);
    produces uninitialized(p[0..1]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
