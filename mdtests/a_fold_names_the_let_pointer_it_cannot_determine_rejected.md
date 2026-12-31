# A fold names the `let` pointer it cannot determine

The `where` clause relates `w` to a stored pointer. A fold finds a `let`
pointer only from a stored integer word or from a held resource.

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
fail: `fold(box_of(b))` cannot tell which pointer `w` is; it finds a `let` pointer only from a stored integer word (`word == address(w)`) or from a resource held for it
```
