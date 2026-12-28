# a call that assembles a resource shows the member its range selects

`e(q)` holds no bytes, so a call could assemble it from nothing. Whoever opens it is told
that `q->a` lies in the object `q` designates, so assembling it shows that, as a
written `fold` does.

```c filename=run.c
struct S { int b; int a[4]; int c; };
int g(struct S *q) { int *t = &q->a[0]; return 0; }
int f(struct S *q) { return g(q); }
```

```click
verifying "run.c";

resource e(q: struct S*) { owns q->a[0..0]; }
int32 g(struct S* q) { owns e(q); ensures result == 0; } by { unfold(e(q)); step_until(function.exit); fold(e(q)); close(); }
int32 f(struct S* q) { ensures result == 0; }
```

```expect
fail: missing resource fact `owns e(q)`
```
