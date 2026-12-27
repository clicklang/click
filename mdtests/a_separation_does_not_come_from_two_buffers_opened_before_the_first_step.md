# A separation does not come from two buffers opened before the first step

After the swap `buf(q)` owns `a[0]`. The proof opens both buffers before the
function's first step. The exit returns `buf(p)` and `buf(q)`, and the caller
keeps neither of their old bodies beside them.

```c filename=t.c
struct s { int *d; int n; };
void nop(void);
void f(struct s *p, struct s *q, int *a, int *b) {
    p->d = b;
    q->d = a;
    p->n = 0;
    nop();
}
```

```click
verifying "t.c";

resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }

extern void nop() { ensures 0 == 0; }

void f(struct s* p, struct s* q, int32* a, int32* b) {
    owns buf(p);
    owns buf(q);
    requires aligned(p, 8);
    requires aligned(q, 8);
    requires p->d == a;
    requires q->d == b;
    requires p->n == 1;
    requires q->n == 1;
    ensures separate(buf(q), memory(a[0]));
} by {
    with (buf(p)) { with (buf(q)) { step(); step(); } }
    with (buf(p)) { step(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures separate(buf(q), memory(a[0]))` failed
```
