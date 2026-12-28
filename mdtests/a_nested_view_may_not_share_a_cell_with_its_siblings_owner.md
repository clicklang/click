# A nested view may not share a cell with its sibling's owner

`pr(p, q)` owns `vw(p)`, which views `*p`, beside `*q`. With `p == q`, `f` owns
the one cell. Folding `vw(p)` over it would let `g` view and write the same cell:
`g` would prove 0 and return 1. The inner fold is refused.

```c filename=main.c
int g(int *p, int *q) { int a = *p; *q = a + 1; return *p; }
int f(int *p, int *q) { int r = g(p, q); return r; }
```

```click
resource vw(p: int32*) { views *p; }
resource pr(p: int32*, q: int32*) { owns vw(p); owns *q; }
verifying "main.c";
int32 g(int32* p, int32* q) {
    requires *p == 0;
    views vw(p);
    owns *q;
    ensures result == 0;
} by {
    observe(vw(p));
    step_until(function.exit);
    close();
}
int32 f(int32* p, int32* q) {
    requires *p == 0;
    owns *p;
    requires p == q;
    ensures result == 0;
} by {
    fold(vw(p));
    fold(pr(p, q));
    unfold(pr(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: `fold(vw(p))` body views memory no borrow holds
```
