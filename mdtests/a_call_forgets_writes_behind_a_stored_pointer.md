# A call forgets writes behind a stored pointer

`hold(s)` owns the memory `s->p` points at, and `w` returns it unwritten. The
write through the equal pointer `q` says nothing after the call.

```c filename=t.c
struct S { int *p; };
int *w(struct S *s) { return s->p; }
int f(struct S *s, int *q) {
    *q = 1;
    int *r = w(s);
    return *q;
}
```

```click
verifying "t.c";
resource hold(s: struct S*) {
    owns s->p;
    owns s->p[0..1];
}
int32* w(struct S* s) {
    consumes hold(s);
    produces s->p;
    produces uninitialized(result[0..1]);
    ensures result == old(s->p);
} by {
    unfold(hold(s));
    step_until(function.exit);
    close();
}
int32 f(struct S* s, int32* q) {
    consumes s->p;
    consumes *q;
    requires s->p == q;
    ensures result == result;
} by {
    step();
    fold(hold(s));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
