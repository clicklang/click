# A fold of a body over a stored pointer

The body names the stored pointer itself, so there is no `let` pointer to find.

```c filename=box.c
struct box {
    int *p;
};

void close_box(struct box *b, int *q) {
}
```

```click
verifying "box.c";

resource box_of(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

void close_box(struct box* b, int32* q) {
    consumes b->p;
    consumes allocation(q, 4);
    consumes q[0..1];
    requires b->p == q;
    produces box_of(b);
} by {
    step_until(function.exit);
    fold(box_of(b));
}
```

```expect
pass
```
