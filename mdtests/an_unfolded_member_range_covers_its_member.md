# Opening a held resource tells its members' bounds

The fold showed that `q->a` lies in the object `q` designates, so after the
unfold the C may form `&q->a[0]`, and a call may be handed the range.

```c filename=run.c
struct S { int b; int a[4]; };
int h(struct S *q) { return 0; }
int g(struct S *q) { int *t = &q->a[0]; return h(q); }
int f(struct S *q) { return g(q); }
```

```click
resource R(q: struct S*) { owns q->a[0..1]; }

verifying "run.c";

int32 h(struct S* q) { owns q->a[0..1]; ensures result == 0; }

int32 g(struct S* q) {
    owns R(q);
    ensures result == 0;
} by {
    unfold(R(q));
    step_until(function.exit);
    fold(R(q));
    close();
}

int32 f(struct S* q) {
    owns q[0..1];
    ensures result == 0;
} by {
    fold(R(q));
    step_until(function.exit);
    unfold(R(q));
    close();
}
```

```expect
pass
```
