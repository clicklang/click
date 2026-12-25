# A struct with an array field is not folded with an unwritten element

`q->v[3]` was never written.

```c filename=t.c
struct q { int n; int v[4]; };
void f(struct q *q) { q->n = 1; q->v[0] = 0; q->v[1] = 1; q->v[2] = 2; }
```

```click
verifying "t.c";

resource wq(q: struct q*) {
    owns *q;
}

void f(struct q* q) {
    consumes uninitialized(*q);
    produces wq(q);
} by {
    step_until(function.exit);
    fold(wq(q));
    close();
}
```

```expect
fail: as initialized memory, but
```
