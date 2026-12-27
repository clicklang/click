# A call forgets writes in a nested resource

The consumed resource owns the written cell through a resource of its own.

```c filename=t.c
struct S { int *p; };
int *w(struct S *s) { return s->p; }
int f(struct S *s, int *q) {
    *q = 1;
    int *r = w(s);
    return *r;
}
```

```click
verifying "t.c";
resource cell(c: int32*) {
    owns c[0..1];
}
resource hold(s: struct S*) {
    owns s->p;
    owns cell(s->p);
}
int32* w(struct S* s) {
    consumes hold(s);
    produces s->p;
    produces uninitialized(result[0..1]);
    ensures result == old(s->p);
} by {
    unfold(hold(s));
    unfold(cell(s->p));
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
    fold(cell(s->p));
    fold(hold(s));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
