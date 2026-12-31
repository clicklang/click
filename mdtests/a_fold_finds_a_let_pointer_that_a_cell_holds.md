# A fold finds a `let` pointer that a cell holds

The `where` clause says that `w` is the pointer stored in `b->p`.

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
    let w: int32* where b->p == w;
    owns b->p;
    owns w[0..1];
    owns allocation(w, 4);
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
