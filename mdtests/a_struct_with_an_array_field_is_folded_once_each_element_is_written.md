# A struct with an array field is folded once each element is written

The stores of the elements together write the whole field.

```c filename=t.c
struct q { int n; int v[4]; };
void f(struct q *q) { q->n = 1; q->v[0] = 0; q->v[1] = 1; q->v[2] = 2; q->v[3] = 3; }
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
pass
```
