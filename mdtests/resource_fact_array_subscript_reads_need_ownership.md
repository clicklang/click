# A subscript that reads memory needs that memory

The body owns the array but not `*q`, which selects the row. `f` changes `*q`
while the resource is folded, so the fact would then describe another row.

```c filename=pick.c
struct S { int m[2][4]; int tail[8]; };
int h(struct S *s, int *q) { s->m[0][1] = 0; s->m[1][1] = 1; return 0; }
int g(struct S *s, int *q) { return s->m[*q][1]; }
int f(struct S *s, int *q) { *q = 0; h(s, q); *q = 1; return g(s, q); }
```

```click
resource pick(s: struct S*, q: int32*) { owns s->m; fact s->m[*q][1] == 0; }
verifying "pick.c";
int32 h(struct S *s, int32 *q) { requires *q == 0; consumes s->m; views *q; ensures result == 0; produces pick(s, q); } by { step(); have s->m[*q][1] == 0 by { close(); } step(); have *q == 0 by { close(); } have s->m[*q][1] == 0 by { close(); } fold(pick(s, q)); step_until(function.exit); close(); }
int32 g(struct S *s, int32 *q) { requires *q == 1; owns pick(s, q); views *q; ensures result == 0; } by { unfold(pick(s, q)); step_until(function.exit); fold(pick(s, q)); close(); }
int32 f(struct S *s, int32 *q) { consumes s->m; owns *q; ensures result == 0; produces pick(s, q); }
```

```expect
fail: fact reads `*q` without a covering contained memory resource with current read authority
```
