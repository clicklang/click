# A pointer is not usable after a loop that may replace its block

Each pass calls `grow`, which may free the block it is given.

```c filename=t.c
int *grow(int *p);
void drop(int *p);
int f(int *a) { int *b = a; int i = 0; while (i < 3) { b = grow(b); i = i + 1; } int r = a == 0; drop(b); return r; }
```

```click
verifying "t.c";
resource blk(p: int32*) { field v: int32; owns p[0..2]; owns allocation(p, 8); fact p != 0; }
extern int32* grow(int32* p) { consumes h: blk(p); produces g: blk(result); }
extern void drop(int32* p) { consumes h: blk(p); }
int32 f(int32* a) { consumes h: blk(a); requires a != 0; ensures 0 == 0; } by { step_until(loop(0).entry); loop { owns h: blk(b); invariant 0 <= i and i <= 3; decreases 3 - i; maintain by { let { g: h } = step(grow, { h: h }); step(); close(); } } step(); step(); step(drop, { h: h }); step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
