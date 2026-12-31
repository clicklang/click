# A fold takes the pointer its body equates with a cell

`b->p == q` says which pointer `q` is, also after the program stored another one.

```c filename=set.c
struct box { int *p; int k; };
void set(struct box *b, int *z) { b->p = z; }
void close_box(struct box *b, int *q) { }
void swap(struct box *b, struct box *e) {
    int *t = b->p;
    b->p = e->p;
    e->p = t;
}
```

```click
verifying "set.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
}

void set(struct box* b, int32* z) {
    owns bx(b);
    consumes z[0..1];
    ensures b->p == z;
} by {
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
    close();
}

void close_box(struct box* b, int32* q) {
    consumes b->p;
    consumes q[0..1];
    requires b->p == q;
    produces bx(b);
} by {
    step_until(function.exit);
    fold(bx(b));
    close();
}

void swap(struct box* b, struct box* e) {
    owns bx(b);
    owns bx(e);
} by {
    unfold(bx(b));
    unfold(bx(e));
    step_until(function.exit);
    fold(bx(b));
    fold(bx(e));
    close();
}
```

```expect
pass
```
