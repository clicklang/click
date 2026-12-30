# A block owned through a resource with a field is not usable after a call frees it

`blk` owns its block in every case. Its field is model data and does not keep
the block when a call takes the resource.

```c filename=t.c
void drop(int *x);
int f(int *p) { drop(p); return p == 0; }
```

```click
verifying "t.c";

resource blk(p: int32*) {
    field v: Integer;
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

extern void drop(int32* x) {
    consumes h: blk(x);
}

int32 f(int32* p) {
    consumes h: blk(p);
    ensures 0 == 0;
} by {
    step(drop, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
