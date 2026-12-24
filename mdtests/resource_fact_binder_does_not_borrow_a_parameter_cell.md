# A quantified pointer is not the parameter it is named after

The body owns the cell of the parameter `p`. The quantified `p` is a different
pointer, equal to `q`, so `p[0]` reads a cell the body does not own.

```c filename=cell.c
int g(int *p, int *q) { return *q; }
int f(int *p, int *q) { *q = 1; return g(p, q); }
```

```click
resource cell(p: int32*, q: int32*) { owns p[0..1]; fact forall (p: int32*) { p == q implies p[0] == 0 }; }
verifying "cell.c";
int32 g(int32 *p, int32 *q) { owns cell(p, q); views *q; ensures result == 0; } by { unfold(cell(p, q)); have *q == 0 by { instantiate(forall (p: int32*) { p == q implies p[0] == 0 }, q); close(); } fold(cell(p,q)); step_until(function.exit); close(); }
int32 f(int32 *p, int32 *q) { owns cell(p, q); owns *q; ensures result == 0; }
```

```expect
fail: fact reads `p[0]` without a covering contained memory resource with current read authority
```
