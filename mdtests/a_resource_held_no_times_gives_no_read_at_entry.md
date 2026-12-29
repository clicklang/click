# A resource held no times gives no read at entry

`k` may be zero, so the caller may hold no `written(p)`.

```c filename=a_resource_held_no_times_gives_no_read_at_entry.c
int f(int *p, int k) { return p[0]; }
```

```click
verifying "a_resource_held_no_times_gives_no_read_at_entry.c";

resource written(q: int32*) { owns q[0..1]; }

int32 f(int32* p, int32 k) {
    requires 0 <= k;
    consumes k of written(p);
} by {
    step_until(function.exit);
}
```

```expect
fail: missing resource fact `views p[0]`
```
