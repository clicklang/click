# A block owned through a named child is not usable after a call frees it

The call takes `blk`, whose child `c` owns the block.

```c filename=t.c
void drop(int *x);
int f(int *p) { drop(p); return p == 0; }
```

```click
verifying "t.c";

resource inner(p: int32*) {
    field w: Integer;
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

resource blk(p: int32*) {
    field v: Integer;
    owns c: inner(p);
    fact c.w == v;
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
